include "Eviction.dfy"

class Memcached
{
  const capacity: nat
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
    ensures nextCas == 1
    ensures store == map[]
    ensures Model() == map[]
  {
    capacity := cap;
    currentTime := 0;
    nextCas := 1;
    store := map[];
    AbstractMapEmpty(0);
  }

  method Set(key: string, val: string, ttl: nat := 0) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures status == STORED
    ensures currentTime == old(currentTime)
    ensures key in Model() && Model()[key] == val
    ensures forall k :: k in Model() && k != key ==> k in old(Model()) && Model()[k] == old(Model())[k]
    ensures (key in old(store) || |old(store)| < capacity) ==> Model() == old(Model())[key := val]
    ensures nextCas == old(nextCas) + 1
    ensures key in store && store[key].cas == old(nextCas)
    ensures store[key].expiresAt == (if ttl == 0 then 0 else old(currentTime) + ttl)
    ensures store[key].lastUsed == old(currentTime)
    ensures forall k :: k in store && k != key ==> k in old(store) && store[k] == old(store)[k]
    ensures (key in old(store) || |old(store)| < capacity) ==> store.Keys == old(store).Keys + {key}
    ensures (key !in old(store) && |old(store)| == capacity) ==>
              exists v :: v in old(store) && store.Keys == (old(store).Keys - {v}) + {key} &&
                          (forall j :: j in old(store) ==> old(store)[v].lastUsed <= old(store)[j].lastUsed)
  {
    ghost var victimG: string := key;
    if key !in store && |store| == capacity {
      var victim := FindLRUVictim(store);
      victimG := victim;
      AbstractMapRemove(store, victim, currentTime);
      var smaller := store - {victim};
      assert smaller.Keys == store.Keys - {victim};
      store := smaller;
    }
    var exp: nat := if ttl == 0 then 0 else currentTime + ttl;
    var e := Entry(val, exp, nextCas, currentTime);
    AbstractMapSet(store, key, e, currentTime);
    assert (store[key := e]).Keys == store.Keys + {key};
    store := store[key := e];
    nextCas := nextCas + 1;
    assert (key !in old(store) && |old(store)| == capacity) ==>
             (victimG in old(store) &&
              store.Keys == (old(store).Keys - {victimG}) + {key} &&
              (forall j :: j in old(store) ==> old(store)[victimG].lastUsed <= old(store)[j].lastUsed));
    assert (key !in old(store) && |old(store)| == capacity) ==>
             (exists v :: v in old(store) && store.Keys == (old(store).Keys - {v}) + {key} &&
                          (forall j :: j in old(store) ==> old(store)[v].lastUsed <= old(store)[j].lastUsed));
    return STORED;
  }

  method Get(key: string) returns (res: GetResult)
    requires Valid()
    modifies this
    ensures Valid()
    ensures key in old(Model()) ==> res.Hit? && res.val == old(Model())[key]
    ensures key !in old(Model()) ==> res == Miss
    ensures Model() == old(Model())
    ensures res.Hit? ==> key in store && res.cas == store[key].cas
    ensures nextCas == old(nextCas) && currentTime == old(currentTime)
    ensures forall k :: k in store ==>
              k in old(store) && store[k].val == old(store)[k].val &&
              store[k].expiresAt == old(store)[k].expiresAt && store[k].cas == old(store)[k].cas
    ensures forall k :: k in store && k != key ==> k in old(store) && store[k] == old(store)[k]
    ensures res.Hit? ==> store.Keys == old(store).Keys && store[key].lastUsed == currentTime
  {
    if key !in store {
      return Miss;
    }
    var entry := store[key];
    if !IsAlive(entry, currentTime) {
      AbstractMapExt(store, store - {key}, currentTime);
      store := store - {key};
      return Miss;
    }
    var touched := entry.(lastUsed := currentTime);
    AbstractMapExt(store, store[key := touched], currentTime);
    store := store[key := touched];
    return Hit(entry.val, entry.cas);
  }

  method Delete(key: string) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures currentTime == old(currentTime) && nextCas == old(nextCas)
    ensures key in old(Model()) ==> status == DELETED
    ensures key !in old(Model()) ==> status == NOT_FOUND
    ensures Model() == old(Model()) - {key}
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
  {
    currentTime := currentTime + n;
  }

  method Cas(key: string, val: string, ttl: nat, token: nat) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures currentTime == old(currentTime)
    ensures !(key in old(store) && IsAlive(old(store)[key], old(currentTime))) ==>
              status == NOT_FOUND && store == old(store) && nextCas == old(nextCas) && Model() == old(Model())
    ensures (key in old(store) && IsAlive(old(store)[key], old(currentTime)) && old(store)[key].cas != token) ==>
              status == EXISTS && store == old(store) && nextCas == old(nextCas) && Model() == old(Model())
    ensures (key in old(store) && IsAlive(old(store)[key], old(currentTime)) && old(store)[key].cas == token) ==>
              status == STORED &&
              Model() == old(Model())[key := val] &&
              nextCas == old(nextCas) + 1 &&
              store.Keys == old(store).Keys &&
              key in store &&
              store[key].val == val &&
              store[key].cas == old(nextCas) &&
              store[key].expiresAt == (if ttl == 0 then 0 else old(currentTime) + ttl) &&
              store[key].lastUsed == old(currentTime) &&
              (forall k :: k in store && k != key ==> k in old(store) && store[k] == old(store)[k])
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
    ensures currentTime == old(currentTime)
    ensures key in old(Model()) ==>
              status == NOT_STORED && store == old(store) && nextCas == old(nextCas) && Model() == old(Model())
    ensures key !in old(Model()) ==>
              status == STORED &&
              key in Model() && Model()[key] == val &&
              nextCas == old(nextCas) + 1 &&
              key in store &&
              store[key].cas == old(nextCas) &&
              store[key].expiresAt == (if ttl == 0 then 0 else old(currentTime) + ttl) &&
              store[key].lastUsed == old(currentTime)
    ensures (key !in old(Model()) && (key in old(store) || |old(store)| < capacity)) ==>
              Model() == old(Model())[key := val] && store.Keys == old(store).Keys + {key}
  {
    InAbstractMap(store, key, currentTime);
    if key in store && IsAlive(store[key], currentTime) {
      return NOT_STORED;
    }
    status := Set(key, val, ttl);
  }

  method Replace(key: string, val: string, ttl: nat := 0) returns (status: Status)
    requires Valid()
    modifies this
    ensures Valid()
    ensures currentTime == old(currentTime)
    ensures key !in old(Model()) ==>
              status == NOT_STORED && store == old(store) && nextCas == old(nextCas) && Model() == old(Model())
    ensures key in old(Model()) ==>
              status == STORED &&
              Model() == old(Model())[key := val] &&
              nextCas == old(nextCas) + 1 &&
              store.Keys == old(store).Keys &&
              key in store &&
              store[key].cas == old(nextCas) &&
              store[key].expiresAt == (if ttl == 0 then 0 else old(currentTime) + ttl) &&
              store[key].lastUsed == old(currentTime) &&
              (forall k :: k in store && k != key ==> k in old(store) && store[k] == old(store)[k])
  {
    InAbstractMap(store, key, currentTime);
    if !(key in store && IsAlive(store[key], currentTime)) {
      return NOT_STORED;
    }
    status := Set(key, val, ttl);
  }
}