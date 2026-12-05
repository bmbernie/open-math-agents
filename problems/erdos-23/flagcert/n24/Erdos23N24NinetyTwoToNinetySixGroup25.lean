import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup25
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xce6}) := [
  (273278411035037931600000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xce6 (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (4878895648897701806760000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce6 0x34 0x10001000f0f 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xce6, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup25
