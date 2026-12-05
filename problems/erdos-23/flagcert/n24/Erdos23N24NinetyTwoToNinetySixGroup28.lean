import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup28
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x44b}) := [
  (150250177959610887774000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x44b 0x3e 0x100010117 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x44b, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup28
