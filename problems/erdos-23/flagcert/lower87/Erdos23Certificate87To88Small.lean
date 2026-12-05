import DegreePrunedRootReplay
import FlagHosts7

namespace Erdos23Certificate87To88.Small
open Erdos23Enumeration
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def group0 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0x3, [
    (16831455354909, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0x3 [(0x0, 2406), (0x1, 4208), (0x2, -691), (0x4, -691), (0x6, -1786), (0x8, 380), (0x9, 780), (0xa, -1196), (0xc, -1196), (0xe, -2937), (0x10, 380), (0x11, 780), (0x12, -1196), (0x14, -1196), (0x16, -2937), (0x18, -1578), (0x19, -199), (0x1a, -2663), (0x1c, -2663), (0x1e, -5583)], by decide⟩),
    (129536608766739, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0x3 [(0x0, -2829), (0x1, -2682), (0x2, -1443), (0x4, -1443), (0x6, -988), (0x8, 849), (0x9, 628), (0xa, 1169), (0xc, 1169), (0xe, 1847), (0x10, 849), (0x11, 628), (0x12, 1169), (0x14, 1169), (0x16, 1847), (0x18, 2948), (0x19, 3371), (0x1a, 3499), (0x1c, 3499), (0x1e, 4539)], by decide⟩)
  ]⟩

def score0 (B : AdjMatrix 7) : ℤ := group0.evaluate B (degreePrunedRootSource B 5 0x3)

def group1 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0xb, [
    (125069623435554, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0xb [(0x0, 3210), (0x1, 3423), (0x2, 661), (0x4, 661), (0x6, -1290), (0x8, 661), (0xa, -1290), (0xc, -1290), (0xe, -2675), (0x10, -910), (0x11, -1473), (0x12, -2132), (0x14, -2132), (0x16, -3183), (0x18, -2132), (0x1a, -3183), (0x1c, -3183), (0x1e, -4182)], by decide⟩)
  ]⟩

def score1 (B : AdjMatrix 7) : ℤ := group1.evaluate B (degreePrunedRootSource B 5 0xb)

def group2 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0x4c, [
    (4089583446000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0x4c, by decide⟩)
  ]⟩

def score2 (B : AdjMatrix 7) : ℤ := group2.evaluate B (degreePrunedRootSource B 5 0x4c)

def group3 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0x4d, [
    (9310429400760, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0x4d [(0x0, -658), (0x1, -4494), (0x2, 871), (0x4, -1291), (0x5, -4796), (0x8, 1863), (0xa, 2674), (0xc, 726), (0x10, 1863), (0x12, 2674), (0x14, 726), (0x18, 2618), (0x1a, 4199), (0x1c, 2676)], by decide⟩)
  ]⟩

def score3 (B : AdjMatrix 7) : ℤ := group3.evaluate B (degreePrunedRootSource B 5 0x4d)

def group4 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0x56, [
    (65672790317472, ⟨RootedGraphRow.ofMomentOneCompact (k := 5) (by decide) 0x56 [(0x0, 504), (0x1, 2898), (0x2, 2898), (0x3, 4702), (0x4, 36), (0x8, -2180), (0x9, 96), (0xc, -2270), (0x10, -2180), (0x12, 96), (0x14, -2270), (0x18, -4340), (0x1c, -4711)], by decide⟩)
  ]⟩

def score4 (B : AdjMatrix 7) : ℤ := group4.evaluate B (degreePrunedRootSource B 5 0x56)

def group5 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0x5e, [
    (130297896000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0x5e, by decide⟩)
  ]⟩

def score5 (B : AdjMatrix 7) : ℤ := group5.evaluate B (degreePrunedRootSource B 5 0x5e)

def group6 : EvaluatedRootGroup 25 7 87 88 :=
  EvaluatedRootGroup.plain ⟨5, 0xde, [
    (3429042252000000000000, ⟨RootedGraphRow.ofUpperCompact (k := 5) (by decide) 0xde, by decide⟩)
  ]⟩

def score6 (B : AdjMatrix 7) : ℤ := group6.evaluate B (degreePrunedRootSource B 5 0xde)


def smallGroups : List (RootedRowGroup 25 7 87 88) :=
  [group0.group, group1.group, group2.group, group3.group, group4.group, group5.group, group6.group]

def smallRows : List (ℕ × GraphRow 25 7 87 88) :=
  (smallGroups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)

def smallCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 87 88) := [
  ⟨group0, degreePrunedRootSource B 5 0x3⟩,
  ⟨group1, degreePrunedRootSource B 5 0xb⟩,
  ⟨group2, degreePrunedRootSource B 5 0x4c⟩,
  ⟨group3, degreePrunedRootSource B 5 0x4d⟩,
  ⟨group4, degreePrunedRootSource B 5 0x56⟩,
  ⟨group5, degreePrunedRootSource B 5 0x5e⟩,
  ⟨group6, degreePrunedRootSource B 5 0xde⟩,
]

def smallScore (word : ℕ) : ℤ :=
  evaluateWithCache (matrix 7 word) (smallCache (matrix 7 word))

theorem smallScore_eq (word : ℕ) : smallScore word =
    certifiedScore smallRows (matrix 7 word) := by
  unfold smallScore smallRows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl


end Erdos23Certificate87To88.Small
