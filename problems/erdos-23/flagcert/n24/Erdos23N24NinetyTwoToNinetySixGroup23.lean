import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup23
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4ad}) := [
  (3981099366222379077600000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ad (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (11372210763680299357440000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ad (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (2668775529572559986040000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4ad 0x2a 0x11000001330032 0x0, rfl, rfl⟩),
  (3226743733783335935400000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4ad 0x3 0x111051101310110 0x0, rfl, rfl⟩),
  (696074566678831882080000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4ad 0x15 0x101051500000504 0x1, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4ad, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup23
