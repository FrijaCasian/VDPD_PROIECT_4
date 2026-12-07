include "Cache.dfy"

method Main()
{
  var cache := new Memcached(2);
  assert cache.Valid();
  assert cache.Model() == map[];

  // Lookup in an empty cache misses.
  var g0 := cache.Get("missing");
  assert g0 == Miss;

  // CAS on a key that was never stored.
  assert !("missing" in cache.store && IsAlive(cache.store["missing"], cache.currentTime));
  var c0 := cache.Cas("missing", "x", 0, 1);
  assert c0 == NOT_FOUND;

  // Set then Get returns the value.
  var s1 := cache.Set("k1", "v1");
  assert s1 == STORED;
  var g1 := cache.Get("k1");
  assert g1.Hit? && g1.val == "v1";

  // Delete removes it, a second Delete finds nothing.
  var d1 := cache.Delete("k1");
  assert d1 == DELETED;
  var g2 := cache.Get("k1");
  assert g2 == Miss;
  var d2 := cache.Delete("k1");
  assert d2 == NOT_FOUND;

  // Time advances.
  cache.Tick(5);
  
  var g3 := cache.Get("k1");
  assert g3 == Miss;
}