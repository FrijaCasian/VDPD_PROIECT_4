include "Types.dfy"

// Returns a key whose entry has the smallest lastUsed (the least recently used).
method FindLRUVictim(store: map<string, Entry>) returns (victim: string)
  requires |store| > 0
  ensures victim in store
  ensures forall k :: k in store ==> store[victim].lastUsed <= store[k].lastUsed
{
  var keys := store.Keys;
  victim :| victim in keys;
  keys := keys - {victim};
  while keys != {}
    invariant keys <= store.Keys
    invariant victim in store
    invariant forall k :: k in store && k !in keys ==> store[victim].lastUsed <= store[k].lastUsed
    decreases |keys|
  {
    var k :| k in keys;
    if store[k].lastUsed < store[victim].lastUsed {
      victim := k;
    }
    keys := keys - {k};
  }
}