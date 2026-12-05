import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup24
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xce2}) := [
  (2522095789554512297280000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xce2 (-5) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (677699463418806573360000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce2 0x39 0x100010055d 0x0, rfl, rfl⟩),
  (940988680706698885800000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce2 0x1 0x110011001100d44 0x0, rfl, rfl⟩),
  (1155976517211767143200000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce2 0x3e 0x10001031b 0x0, rfl, rfl⟩),
  (1090511918252285640804000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce2 [(0x0, -3732), (0x1, 13748), (0x2, -25386), (0x3, 16626), (0x4, 6394), (0x6, -7748), (0x8, -14408), (0x9, 17961), (0xa, -17348), (0xb, -15869), (0x10, -6065), (0x14, 36720), (0x18, -34167), (0x20, -6065), (0x24, 36720), (0x28, -34167), (0x30, 1644), (0x34, -39016), (0x38, 32593)], rfl, rfl⟩),
  (732534532146138880620000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce2 [(0x0, 30665), (0x1, -4492), (0x2, 20746), (0x3, -28872), (0x4, 24733), (0x6, -2102), (0x8, 49438), (0x9, -20032), (0xa, -2010), (0xb, -31860), (0x10, 19940), (0x14, -6569), (0x18, 25704), (0x20, 19940), (0x24, -6569), (0x28, 25704), (0x30, 15540), (0x34, 18276), (0x38, -22723)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xce2, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup24
