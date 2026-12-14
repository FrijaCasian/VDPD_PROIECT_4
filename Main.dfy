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

method TestLRU()
{
  var lru := new Memcached(2);
  var _ := lru.Set("k1", "v1");
  lru.Tick(1);
  var _ := lru.Set("k2", "v2");
  lru.Tick(1);
  var _ := lru.Get("k1");
  lru.Tick(1);

  assert lru.store.Keys == {"k1", "k2"};
  assert lru.store["k2"].lastUsed < lru.store["k1"].lastUsed;

  var _ := lru.Set("k3", "v3");
  assert "k1" in lru.Model();
  assert "k3" in lru.Model();
  assert "k2" !in lru.Model();
}

method Main()
{
  TestEmptyAndBasic();
  TestDeleteAndTick();
  TestLRU();
}