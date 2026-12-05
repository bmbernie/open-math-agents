import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x3}) := [
  (178290467489196049680000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x3 (-6) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (286624112462739291240000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x3 0x39 0x40405440545455 0x0, rfl, rfl⟩),
  (16710738386686233120000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x3 0x0 0x5757575657565600 0x0, rfl, rfl⟩),
  (285449812414136813520000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x3 0x1 0x5755555555555554 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x3, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup12
