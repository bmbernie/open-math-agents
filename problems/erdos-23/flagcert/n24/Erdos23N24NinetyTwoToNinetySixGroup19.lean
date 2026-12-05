import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup19
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4a3}) := [
  (2872627474127428876320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4a3 (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (2746778246043585304320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4a3 (-5) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (6457213254483887132160000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4a3 (-6) (fun p => (p.testBit 5).toNat), rfl, rfl⟩),
  (3884114173823009751240000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4a3 0x3e 0x100020217 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4a3, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup19
