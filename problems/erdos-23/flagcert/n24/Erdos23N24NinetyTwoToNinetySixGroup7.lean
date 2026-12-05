import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup7
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4a0}) := [
  (163742082775384168440000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x4a0, rfl, rfl⟩),
  (959775005242213942320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4a0 (-6) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (193764849550507954603500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4a0 [(0x7, -35355), (0xb, 35355), (0x15, 35355), (0x19, -35355), (0x26, 35355), (0x2a, -35355), (0x34, -35355), (0x38, 35355)], rfl, rfl⟩),
  (431817106245448505158500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4a0 [(0x3, -20750), (0x5, -28406), (0x6, -25756), (0x7, 29741), (0x9, 28406), (0xa, 25756), (0xb, -13264), (0x11, 20750), (0x14, 25756), (0x15, -7186), (0x18, -25756), (0x19, -9290), (0x22, 20750), (0x24, 28406), (0x26, -9290), (0x28, -28406), (0x2a, -7186), (0x30, -20750), (0x34, -13264), (0x38, 29741)], rfl, rfl⟩),
  (280733056877105682696000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4a0 [(0x0, -66810), (0x1, -15422), (0x2, -15422), (0x3, 642), (0x4, -15422), (0x5, 642), (0x6, 642), (0x7, 22651), (0x8, -15422), (0x9, 642), (0xa, 642), (0xb, 22651), (0x10, -15422), (0x11, 642), (0x14, 642), (0x15, 22651), (0x18, 642), (0x19, 22651), (0x20, -15422), (0x22, 642), (0x24, 642), (0x26, 22651), (0x28, 642), (0x2a, 22651), (0x30, 642), (0x34, 22651), (0x38, 22651)], rfl, rfl⟩),
  (102765573180547240078500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4a0 [(0x0, 42062), (0x1, 1357), (0x2, 1357), (0x3, 15520), (0x4, 1357), (0x5, 15520), (0x6, 15520), (0x7, -25810), (0x8, 1357), (0x9, 15520), (0xa, 15520), (0xb, -25810), (0x10, 1357), (0x11, 15520), (0x14, 15520), (0x15, -25810), (0x18, 15520), (0x19, -25810), (0x20, 1357), (0x22, 15520), (0x24, 15520), (0x26, -25810), (0x28, 15520), (0x2a, -25810), (0x30, 15520), (0x34, -25810), (0x38, -25810)], rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4a0}) := [
  (272493352861689353625000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4a0 0x3a 0x10003202ff 0x0, rfl, rfl⟩),
  (210119234957864642025000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4a0 0x3c 0x400020fff 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4a0, [part0, part6].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup7
