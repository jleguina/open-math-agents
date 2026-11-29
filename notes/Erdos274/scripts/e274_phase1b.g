# Erdos 274 / HSC, order 1440, phase 1b: redo the pyramidal test with the definition of Berger,
# Felzenbaum and Fraenkel (Fund. Math. 128 (1987)): G is pyramidal if it has a chain
# 1 = G_n < ... < G_1 < G_0 = G with [G_{k-1} : G_k] the least prime dividing |G_{k-1}|.
# Two implementations, which must agree:
#   PyrChain: that definition, searching subgroups of least-prime index (LowIndexSubgroups);
#   PyrTower: a Sylow tower of supersolvable type (the Sylow subgroup for the largest prime is
#             normal, and recursively in the quotient).
# For each id in IDS (groups called pyramidal by the looser test of e274_phase1.g): if not
# pyramidal by BFF, run the CORE index check as in phase 1. Output: "id bff_pyramidal",
# "id missing <indices>", "id candidate", or "id DISAGREE" if the two tests differ.
CORE := [4, 6, 8, 12, 16, 18, 24, 30, 32];;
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
  t := PyrTower(G);
  c := PyrChain(G);
  if t <> c then
    AppendTo(OUT, i, " DISAGREE tower=", t, " chain=", c, "\n");
  elif t then
    AppendTo(OUT, i, " bff_pyramidal\n");
  else
    L := LowIndexSubgroups(G, 32);
    idx := Set(List(L, U -> Index(G, U)));
    miss := Filtered(CORE, a -> not a in idx);
    if miss = [] then
      AppendTo(OUT, i, " candidate\n");
    else
      AppendTo(OUT, i, " missing ", miss, "\n");
    fi;
  fi;
od;
QUIT;
