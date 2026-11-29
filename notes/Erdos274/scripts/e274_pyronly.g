# Erdos 274 / HSC, order 1440: both pyramidal tests of e274_phase1b.g (PyrChain, PyrTower) for
# the ids in IDS, without the index check. Output "id tower=<bool> chain=<bool>".
# Usage: set IDS and OUT before reading this file.
PyrTower := function(G)
  local p, P, hom;
  if Size(G) = 1 then return true; fi;
  p := Maximum(PrimeDivisors(Size(G)));
  P := SylowSubgroup(G, p);
  if not IsNormal(G, P) then return false; fi;
  hom := NaturalHomomorphismByNormalSubgroup(G, P);
  return PyrTower(Image(hom));
end;;
PyrChain := function(G)
  local p, L, H;
  if Size(G) = 1 then return true; fi;
  p := Minimum(PrimeDivisors(Size(G)));
  L := Filtered(LowIndexSubgroups(G, p), H -> Index(G, H) = p);
  for H in L do
    if PyrChain(H) then return true; fi;
  od;
  return false;
end;;
for i in IDS do
  G := SmallGroup(1440, i);
  AppendTo(OUT, i, " tower=", PyrTower(G), " chain=", PyrChain(G), "\n");
od;
QUIT;
