import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup11
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 5 ∧ r.row.word = 0xc}) := [
  (299560056349184547840000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 5) (by decide) 0xc (-7) (fun p => (p.testBit 4).toNat), rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨5, 0xc, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup11
