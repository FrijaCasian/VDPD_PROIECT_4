include "Eviction.dfy"

class Memcached
{
  var capacity: nat
  var currentTime: nat
  var nextCas: nat
  var store: map<string, Entry>

  ghost function Model(): map<string, string>
    reads this
  {
    AbstractMap(store, currentTime)
  }

  ghost predicate Valid()
    reads this
  {
    capacity > 0 &&
    |store| <= capacity &&
    forall k :: k in store ==> store[k].cas < nextCas
  }

  constructor(cap: nat)
    requires cap > 0
    ensures Valid()
    ensures capacity == cap
    ensures currentTime == 0
    ensures Model() == map[]
    ensures store == map[]
  {
    capacity := cap;
    currentTime := 0;
    nextCas := 1;
    store := map[];
  }

  method Set(key: string, val: string, ttl: nat := 0) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures status == STORED
    ensures key in Model() && Model()[key] == val
    ensures currentTime == old(currentTime)
    ensures (key in old(store) || |old(store)| < capacity) ==>
              Model() == old(Model())[key := val] &&
              store == old(store)[key := Entry(val, if ttl == 0 then 0 else currentTime + ttl, old(nextCas), currentTime)]
    ensures (key !in old(store) && |old(store)| == capacity) ==>
              exists victim :: victim in old(store) &&
                (forall x :: x in old(store) ==> old(store)[victim].lastUsed <= old(store)[x].lastUsed) &&
                Model() == (old(Model()) - {victim})[key := val]
  {
    var exp: nat := if ttl == 0 then 0 else currentTime + ttl;
    var e := Entry(val, exp, nextCas, currentTime);

    if key !in store && |store| == capacity {
      var victim := FindLRUVictim(store);
      AbstractMapRemove(store, victim, currentTime);
      store := store - {victim};
      AbstractMapSet(store, key, e, currentTime);
      store := store[key := e];
    }else{
      AbstractMapSet(store, key, e, currentTime);
      if key in store {
        assert (store[key := e]).Keys == store.Keys;
      }
    store := store[key := e];
    }
    nextCas := nextCas + 1;
    return STORED;
  }

  method Get(key: string) returns (res: GetResult)
    requires Valid()
    modifies this
    ensures Valid()
    ensures key in old(Model()) ==> res.Hit? && res.val == old(Model())[key]
    ensures key in old(Model()) ==>
          res.Hit? && res.val == old(Model())[key] && res.cas == old(store)[key].cas
    ensures key !in old(Model()) ==> res == Miss
    ensures key in old(Model()) ==>
            store == old(store)[key := old(store)[key].(lastUsed := currentTime)]
    ensures currentTime == old(currentTime)
    ensures Model() == old(Model())
  {
    if key !in store {
      return Miss;
    }
    var entry := store[key];
    if !IsAlive(entry, currentTime) {
      store := store - {key};
      return Miss;
    }
    store := store[key := entry.(lastUsed := currentTime)];
    return Hit(entry.val, entry.cas);
  }
   method Delete(key: string) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures key in old(Model()) ==> status == DELETED
    ensures key !in old(Model()) ==> status == NOT_FOUND
    ensures Model() == old(Model()) - {key}
    ensures currentTime == old(currentTime)
  {
    var live := key in store && IsAlive(store[key], currentTime);
    AbstractMapRemove(store, key, currentTime);
    store := store - {key};
    return if live then DELETED else NOT_FOUND;
  }
   method Tick(n: nat)
    requires Valid()
    modifies this
    ensures Valid()
    ensures currentTime == old(currentTime) + n
    ensures store == old(store) && nextCas == old(nextCas)
    ensures forall k :: k in Model() ==> k in old(Model()) && Model()[k] == old(Model())[k]
    ensures forall k :: k in Model() <==>
          (k in old(store) && IsAlive(old(store)[k], old(currentTime) + n))
  {
    currentTime := currentTime + n;
  }
  method Cas(key: string, val: string, ttl: nat, token: nat) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures currentTime == old(currentTime)
    ensures !(key in old(store) && IsAlive(old(store)[key], old(currentTime))) ==>
              status == NOT_FOUND && Model() == old(Model())
    ensures (key in old(store) && IsAlive(old(store)[key], old(currentTime)) && old(store)[key].cas != token) ==>
              status == EXISTS && Model() == old(Model())
    ensures (key in old(store) && IsAlive(old(store)[key], old(currentTime)) && old(store)[key].cas == token) ==>
              status == STORED && Model() == old(Model())[key := val]
  {
    if !(key in store && IsAlive(store[key], currentTime)) {
      return NOT_FOUND;
    }
    if store[key].cas != token {
      return EXISTS;
    }
    var exp: nat := if ttl == 0 then 0 else currentTime + ttl;
    var e := Entry(val, exp, nextCas, currentTime);
    AbstractMapSet(store, key, e, currentTime);
    assert (store[key := e]).Keys == store.Keys;
    store := store[key := e];
    nextCas := nextCas + 1;
    return STORED;
  }
  

method Add(key: string, val: string, ttl: nat := 0) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures capacity == old(capacity)
    ensures currentTime == old(currentTime)
    ensures key in old(Model()) ==> status == NOT_STORED && Model() == old(Model())
    ensures key !in old(Model()) ==> status == STORED && key in Model() && Model()[key] == val
    ensures (key !in old(Model()) && (key in old(store) || |old(store)| < capacity)) ==>
              Model() == old(Model())[key := val]
  {
    if key in store && IsAlive(store[key], currentTime) {
      return NOT_STORED;
    }
    if key !in store && |store| == capacity {
      var victim := FindLRUVictim(store);
      store := store - {victim};
    }
    var exp: nat := if ttl == 0 then 0 else currentTime + ttl;
    var e := Entry(val, exp, nextCas, currentTime);
    AbstractMapSet(store, key, e, currentTime);
    store := store[key := e];
    nextCas := nextCas + 1;
    return STORED;
  }

  
  method Replace(key: string, val: string, ttl: nat := 0) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures capacity == old(capacity)
    ensures currentTime == old(currentTime)
    ensures key !in old(Model()) ==> status == NOT_STORED && Model() == old(Model())
    ensures key in old(Model()) ==> status == STORED && Model() == old(Model())[key := val]
  {
    if !(key in store && IsAlive(store[key], currentTime)) {
      if key in store {
        AbstractMapRemove(store, key, currentTime);
        store := store - {key};
      }
      return NOT_STORED;
    }
    var exp: nat := if ttl == 0 then 0 else currentTime + ttl;
    var e := Entry(val, exp, nextCas, currentTime);
    AbstractMapSet(store, key, e, currentTime);
    assert (store[key := e]).Keys == store.Keys;
    store := store[key := e];
    nextCas := nextCas + 1;
    return STORED;
  }

}

method Main()
{
  var cache := new Memcached(2);

  var s1 := cache.Set("k1", "v1");
  assert s1 == STORED;

  var g1 := cache.Get("k1");
  assert g1.Hit? && g1.val == "v1";
}
