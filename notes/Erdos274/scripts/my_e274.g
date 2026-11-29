# Orchestrator's own spot check of the order-1440 computation for Herzog-Schonheim (Erdos 274).
# Shares no code with the agent's scripts. Reads the list IDS (set before this file is read).
# For each id: (1) pyramidal by the chain definition (a subgroup of index the least prime of the
# order, recursively); (2) which indices of CORE occur among the subgroups; (3) whether CORE is
# G-harmonic: nine pairwise disjoint left cosets, one of a subgroup of each index. The search is
# exhaustive, with forward checking: a branch is cut when some index has no coset left that is
# disjoint from the cosets already chosen, and the index with the fewest cosets left is tried next.
CORE := [4, 6, 8, 12, 16, 18, 24, 30, 32];

MyPyramidal := function(G)
  local p, H;
  if Size(G) = 1 then return true; fi;
  p := SmallestPrimeDivisor(Size(G));
  for H in MaximalSubgroupClassReps(G) do
    if Index(G, H) = p and MyPyramidal(H) then return true; fi;
  od;
  return false;
end;

MyHarmonic := function(G)
  local els, n, one, cosetsOf, cls, U, a, V, t, c, k, occurring, search, start, doms, i;
  els := AsSSortedList(G);
  n := Length(els);
  one := PositionSorted(els, One(G));
  cosetsOf := List(CORE, x -> []);
  for cls in ConjugacyClassesSubgroups(G) do
    U := Representative(cls);
    a := Index(G, U);
    k := Position(CORE, a);
    if k <> fail then
      for V in AsList(cls) do
        for t in RightTransversal(G, V) do
          c := BlistList([1 .. n], List(AsList(V), v -> PositionSorted(els, t^-1 * v)));
          Add(cosetsOf[k], c);
        od;
      od;
    fi;
  od;
  occurring := Filtered([1 .. Length(CORE)], i -> Length(cosetsOf[i]) > 0);
  if Length(occurring) < Length(CORE) then
    return [List(occurring, i -> CORE[i]), "missing"];
  fi;
  # doms: for each index not yet placed, the cosets still disjoint from everything chosen
  search := function(levels, doms)
    local best, j, co, rest, newdoms, ok, d, pos;
    if Length(levels) = 0 then return true; fi;
    pos := 1;
    for j in [2 .. Length(levels)] do
      if Length(doms[j]) < Length(doms[pos]) then pos := j; fi;
    od;
    rest := Concatenation([1 .. pos - 1], [pos + 1 .. Length(levels)]);
    for co in doms[pos] do
      newdoms := [];
      ok := true;
      for j in rest do
        d := Filtered(doms[j], x -> SizeBlist(IntersectionBlist(x, co)) = 0);
        if Length(d) = 0 then ok := false; break; fi;
        Add(newdoms, d);
      od;
      if ok and search(levels{rest}, newdoms) then return true; fi;
    od;
    return false;
  end;
  # by left translation the coset of index 4 may be taken to contain the identity
  doms := List([1 .. Length(CORE)], i -> cosetsOf[i]);
  doms[1] := Filtered(doms[1], x -> x[one]);
  if search([1 .. Length(CORE)], doms) then
    return [CORE, "HARMONIC"];
  fi;
  return [CORE, "not harmonic"];
end;

for id in IDS do
  G := SmallGroup(1440, id);
  start := Runtime();
  if MyPyramidal(G) then
    Print(id, "\tpyramidal\t", Runtime() - start, " ms\n");
  else
    r := MyHarmonic(G);
    Print(id, "\tnot-pyramidal\tindices ", r[1], "\t", r[2], "\t", Runtime() - start, " ms\n");
  fi;
od;
QUIT;
