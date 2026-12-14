include "Cache.dfy"

method TestEmptyAndBasic()
{
  var cache := new Memcached(2);
  assert cache.Model() == map[];

  var g0 := cache.Get("missing");
  assert g0 == Miss;

  var s1 := cache.Set("k1", "v1");
  assert s1 == STORED;
  var g1 := cache.Get("k1");
  assert g1.Hit? && g1.val == "v1";
}

method TestDeleteAndTick()
{
  var cache := new Memcached(2);
  var _ := cache.Set("k1", "v1");

  var d1 := cache.Delete("k1");
  assert d1 == DELETED;
  var d2 := cache.Delete("k1");
  assert d2 == NOT_FOUND;

  cache.Tick(5);
  var g3 := cache.Get("k1");
  assert g3 == Miss;
}

method TestExpiryAndCas()
{
  var cache := new Memcached(2);

  var st1 := cache.Set("session_1", "alice", 10);
  assert st1 == STORED;
  var res1 := cache.Get("session_1");
  assert res1 == Hit("alice", 1);

  // After 10 ticks the entry (ttl 10) has expired.
  cache.Tick(10);
  assert cache.currentTime == 10;
  InAbstractMap(cache.store, "session_1", cache.currentTime);
  assert "session_1" !in cache.Model();
  var resExpired := cache.Get("session_1");
  assert resExpired == Miss;

  var st2 := cache.Set("counter", "100", 0);
  assert st2 == STORED;
  var res2 := cache.Get("counter");
  assert res2 == Hit("100", 2);

  // CAS with the right token succeeds and issues a new token.
  var casOk := cache.Cas("counter", "101", 0, 2);
  assert casOk == STORED;
  var res3 := cache.Get("counter");
  assert res3 == Hit("101", 3);

  // CAS with the old token is rejected.
  var casConflict := cache.Cas("counter", "999", 0, 2);
  assert casConflict == EXISTS;

  var st3 := cache.Set("config", "dark_mode", 0);
  assert st3 == STORED;
  var resConfig := cache.Get("config");
  assert resConfig == Hit("dark_mode", 4);

  // The expired entry stays gone.
  var resGone := cache.Get("session_1");
  assert resGone == Miss;
}

method TestLRU()
{
  var lru := new Memcached(2);
  var _ := lru.Set("k1", "v1");
  lru.Tick(1);
  var _ := lru.Set("k2", "v2");
  lru.Tick(1);

  // k1 is alive (it never expires), so Get hits and refreshes its lastUsed.
  InAbstractMap(lru.store, "k1", lru.currentTime);
  assert "k1" in lru.Model();
  var g := lru.Get("k1");
  assert g.Hit?;
  lru.Tick(1);

  assert lru.store.Keys == {"k1", "k2"};
  assert lru.store["k2"].lastUsed < lru.store["k1"].lastUsed;

  // The cache is full, so Set evicts the least recently used entry: k2.
  var _ := lru.Set("k3", "v3");
  assert lru.store.Keys == {"k1", "k3"};
  InAbstractMap(lru.store, "k1", lru.currentTime);
  InAbstractMap(lru.store, "k2", lru.currentTime);
  assert "k1" in lru.Model();
  assert "k3" in lru.Model();
  assert "k2" !in lru.Model();
}

method Main()
{
  TestEmptyAndBasic();
  TestDeleteAndTick();
  TestExpiryAndCas();
  TestLRU();
}