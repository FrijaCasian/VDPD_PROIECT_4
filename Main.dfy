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

  var casMissing := cache.Cas("missing", "x", 0, 1);
  assert casMissing == NOT_FOUND;

  var st1 := cache.Set("session_1", "alice", 10);
  assert st1 == STORED;
  var res1 := cache.Get("session_1");
  assert res1 == Hit("alice", 1);

  cache.Tick(10);
  assert cache.currentTime == 10;
  InAbstractMap(cache.store, "session_1", cache.currentTime);
  assert "session_1" !in cache.Model();

  
  var casExpired := cache.Cas("session_1", "bob", 0, 1);
  assert casExpired == NOT_FOUND;

  var resExpired := cache.Get("session_1");
  assert resExpired == Miss;

  var st2 := cache.Set("counter", "100", 0);
  assert st2 == STORED;
  var res2 := cache.Get("counter");
  assert res2 == Hit("100", 2);

  var casOk := cache.Cas("counter", "101", 0, 2);
  assert casOk == STORED;
  var res3 := cache.Get("counter");
  assert res3 == Hit("101", 3);

  var casConflict := cache.Cas("counter", "999", 0, 2);
  assert casConflict == EXISTS;

  var st3 := cache.Set("config", "dark_mode", 0);
  assert st3 == STORED;
  var resConfig := cache.Get("config");
  assert resConfig == Hit("dark_mode", 4);

  var resGone := cache.Get("session_1");
  assert resGone == Miss;
}

method TestAddAndReplace()
{
  var cache := new Memcached(2);

  var r0 := cache.Replace("a", "v0");
  assert r0 == NOT_STORED;
  assert cache.Model() == map[];

  var a1 := cache.Add("a", "v1", 5);
  assert a1 == STORED;
  assert "a" in cache.Model() && cache.Model()["a"] == "v1";

  var a2 := cache.Add("a", "v2");
  assert a2 == NOT_STORED;
  assert cache.Model()["a"] == "v1";

  var r1 := cache.Replace("a", "v3", 5);
  assert r1 == STORED;
  assert cache.Model()["a"] == "v3";

  cache.Tick(5);
  InAbstractMap(cache.store, "a", cache.currentTime);
  assert "a" !in cache.Model();

  var rExp := cache.Replace("a", "v4");
  assert rExp == NOT_STORED;

  var aExp := cache.Add("a", "v_new");
  assert aExp == STORED;
  assert "a" in cache.Model() && cache.Model()["a"] == "v_new";
}

method TestLRU()
{
  var lru := new Memcached(2);
  var _ := lru.Set("k1", "v1");
  lru.Tick(1);
  var _ := lru.Set("k2", "v2");
  lru.Tick(1);

  InAbstractMap(lru.store, "k1", lru.currentTime);
  assert "k1" in lru.Model();
  var g := lru.Get("k1");
  assert g.Hit?;
  lru.Tick(1);

  assert lru.store.Keys == {"k1", "k2"};
  assert lru.store["k2"].lastUsed < lru.store["k1"].lastUsed;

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
  TestAddAndReplace();
  TestLRU();
}