datatype Entry = Entry(val: string, expiresAt: nat, cas: nat, lastUsed: nat)
datatype Status = STORED | NOT_STORED | DELETED | NOT_FOUND | EXISTS
datatype GetResult = Hit(val: string, cas: nat) | Miss

predicate IsAlive(e: Entry, now: nat)
{
  e.expiresAt == 0 || now < e.expiresAt
}

ghost function AbstractMap(store: map<string, Entry>, now: nat): map<string, string>
{
  map k | k in store && IsAlive(store[k], now) :: store[k].val
}

lemma InAbstractMap(store: map<string, Entry>, k: string, now: nat)
  ensures k in AbstractMap(store, now) <==> (k in store && IsAlive(store[k], now))
{
}

lemma AbstractMapEmpty(now: nat)
  ensures AbstractMap(map[], now) == map[]
{
  assert forall k :: k !in AbstractMap(map[], now);
}

lemma AbstractMapSet(store: map<string, Entry>, key: string, e: Entry, now: nat)
  requires IsAlive(e, now)
  ensures AbstractMap(store[key := e], now) == AbstractMap(store, now)[key := e.val]
{
  var m1 := AbstractMap(store[key := e], now);
  var m2 := AbstractMap(store, now)[key := e.val];
  assert forall k :: k in m1 <==> k in m2;
  assert forall k :: k in m1 ==> m1[k] == m2[k];
}

lemma AbstractMapRemove(store: map<string, Entry>, key: string, now: nat)
  ensures AbstractMap(store - {key}, now) == AbstractMap(store, now) - {key}
{
  var m1 := AbstractMap(store - {key}, now);
  var m2 := AbstractMap(store, now) - {key};
  assert forall k :: k in m1 <==> k in m2;
  assert forall k :: k in m1 ==> m1[k] == m2[k];
}

lemma AbstractMapExt(s1: map<string, Entry>, s2: map<string, Entry>, now: nat)
  requires forall k :: (k in s1 && IsAlive(s1[k], now)) <==> (k in s2 && IsAlive(s2[k], now))
  requires forall k :: (k in s1 && IsAlive(s1[k], now)) ==> s1[k].val == s2[k].val
  ensures AbstractMap(s1, now) == AbstractMap(s2, now)
{
  var m1 := AbstractMap(s1, now);
  var m2 := AbstractMap(s2, now);
  assert forall k :: k in m1 <==> k in m2;
  assert forall k :: k in m1 ==> m1[k] == m2[k];
}