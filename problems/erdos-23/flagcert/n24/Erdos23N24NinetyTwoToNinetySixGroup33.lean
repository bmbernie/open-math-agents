import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup33
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x455}) := [
  (2480885004283336887390000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x455 0x3 0x1115111111113110 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x455, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup33
