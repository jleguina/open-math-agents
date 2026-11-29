# Erdos 274 / HSC, route 1 (GAP), with forward checking. Subgroups from LowIndexSubgroups.
#
# PrefixHarmonic(data, L) decides whether tuple{[1..L]} is G-harmonic: depth-first over the levels
# in order, keeping for every later level the list of its candidate cosets disjoint from all
# cosets chosen so far; a branch is abandoned as soon as some later level (<= L) has no
# candidate left. Exhaustive. CoreDepthFC(G, tuple) returns rec(depth := largest L <= Length(tuple)
# with the prefix of length L harmonic, witness := cosets for that prefix if it is the whole tuple).
# The first coset is a conjugacy class representative of the subgroups of index tuple[1] (left
# translation and conjugation preserve harmonicity).
CorePrepare := function(G, tuple)
  local elts, pos, n, reps, byIndex, a, cosetsOf, allc, k;
  elts := AsSSortedList(G);
  n := Length(elts);
  pos := x -> PositionSorted(elts, x);
  reps := LowIndexSubgroups(G, Maximum(tuple));
  byIndex := rec();
  for a in Set(tuple) do
    byIndex.(String(a)) := Filtered(reps, V -> Index(G, V) = a);
  od;
  cosetsOf := function(V)
    local seen, vs, out, g, c, j;
    seen := BlistList([1 .. n], []);
    vs := AsList(V);
    out := [];
    for g in elts do
      if not seen[pos(g)] then
        c := List(vs, v -> pos(g * v));
        for j in c do seen[j] := true; od;
        Add(out, [V, g, c, BlistList([1 .. n], c)]);
      fi;
    od;
    return out;
  end;
  allc := [];
  for k in [2 .. Length(tuple)] do
    allc[k] := Concatenation(List(Concatenation(List(byIndex.(String(tuple[k])),
                 R -> AsList(ConjugacyClassSubgroups(G, R)))), cosetsOf));
  od;
  return rec(G := G, n := n, pos := pos, tuple := tuple,
             first := byIndex.(String(tuple[1])), allc := allc);
end;;

PrefixHarmonic := function(data, L)
  local rec_, U, c0, b0, lists, k, witness, ok;
  witness := fail;
  rec_ := function(level, lists, chosen)
    local c, newlists, j, dead;
    if level > L then witness := ShallowCopy(chosen); return true; fi;
    for c in lists[level] do
      newlists := [];
      dead := false;
      for j in [level + 1 .. L] do
        newlists[j] := Filtered(lists[j], d -> not ForAny(d[3], x -> c[4][x]));
        if newlists[j] = [] then dead := true; break; fi;
      od;
      if not dead then
        Add(chosen, [c[1], c[2]]);
        if rec_(level + 1, newlists, chosen) then return true; fi;
        Remove(chosen);
      fi;
    od;
    return false;
  end;
  for U in data.first do
    c0 := List(AsList(U), data.pos);
    b0 := BlistList([1 .. data.n], c0);
    lists := [];
    ok := true;
    for k in [2 .. L] do
      lists[k] := Filtered(data.allc[k], d -> not ForAny(d[3], x -> b0[x]));
      if lists[k] = [] then ok := false; break; fi;
    od;
    if ok and rec_(2, lists, [[U, One(data.G)]]) then return witness; fi;
  od;
  return fail;
end;;

CoreDepthFC := function(G, tuple)
  local data, L, w, lastw;
  data := CorePrepare(G, tuple);
  lastw := fail;
  for L in [2 .. Length(tuple)] do
    w := PrefixHarmonic(data, L);
    if w = fail then return rec(depth := L - 1, witness := fail); fi;
    lastw := w;
  od;
  return rec(depth := Length(tuple), witness := lastw);
end;;
