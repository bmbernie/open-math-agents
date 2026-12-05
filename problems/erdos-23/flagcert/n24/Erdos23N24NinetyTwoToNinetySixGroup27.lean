import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup27
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xdf8}) := [
  (616315336110871190640000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xdf8 (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xdf8, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup27
