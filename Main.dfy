include "Cache.dfy"

method Main()
{
  var cache := new Memcached(2);
  assert cache.Valid();
  assert cache.Model() == map[];

  // ne uitam intrun empty cache
  var g0 := cache.Get("missing");
  assert g0 == Miss;

  // facem cas pe o cheie care nu exista
  assert !("missing" in cache.store && IsAlive(cache.store["missing"], cache.currentTime));
  var c0 := cache.Cas("missing", "x", 0, 1);
  assert c0 == NOT_FOUND;

  // set si get pe o cheie care exista
  var s1 := cache.Set("k1", "v1");
  assert s1 == STORED;
  var g1 := cache.Get("k1");
  assert g1.Hit? && g1.val == "v1";

  // primu delete sterge cheia al doilea nu o mai gaseste
  var d1 := cache.Delete("k1");
  assert d1 == DELETED;
  var g2 := cache.Get("k1");
  assert g2 == Miss;
  var d2 := cache.Delete("k1");
  assert d2 == NOT_FOUND;

  // trece timpul
  cache.Tick(5);
  
  var g3 := cache.Get("k1");
  assert g3 == Miss;
}