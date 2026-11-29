# Erdos 274 / HSC, second route: export, for each group id in IDS, every subgroup of index in
# CORE (all conjugates, from ConjugacyClassesSubgroups, a different algorithm from the
# LowIndexSubgroups used by e274_harmonic2.g) as the array of left-coset labels of the group
# elements. The C program e274_search.c then searches pairwise disjoint cosets on its own.
# File format per group: "group <id> <n> <identity position> <number of subgroups>", then for
# each subgroup a line "<index> <label_1> ... <label_n>" (labels 0..index-1).
# Usage: set IDS and DIR before reading this file; writes DIR/g<id>.txt.
CORE := [4, 6, 8, 12, 16, 18, 24, 30, 32];;
for i in IDS do
  G := SmallGroup(1440, i);
  elts := AsSSortedList(G);
  n := Length(elts);
  subs := Concatenation(List(Filtered(ConjugacyClassesSubgroups(G),
            c -> Index(G, Representative(c)) in CORE), AsList));
  f := Concatenation(DIR, "/g", String(i), ".txt");
  out := OutputTextFile(f, false);
  SetPrintFormattingStatus(out, false);
  PrintTo(out, "group ", i, " ", n, " ", PositionSorted(elts, One(G)) - 1, " ", Length(subs), "\n");
  for U in subs do
    lab := ListWithIdenticalEntries(n, -1);
    us := AsList(U);
    k := 0;
    for j in [1 .. n] do
      if lab[j] = -1 then
        for u in us do lab[PositionSorted(elts, elts[j] * u)] := k; od;
        k := k + 1;
      fi;
    od;
    PrintTo(out, String(Index(G, U)), " ", JoinStringsWithSeparator(List(lab, String), " "), "\n");
  od;
  CloseStream(out);
od;
QUIT;
