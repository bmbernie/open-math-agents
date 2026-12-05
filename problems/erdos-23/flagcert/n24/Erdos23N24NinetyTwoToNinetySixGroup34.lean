import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup34
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x44d}) := [
  (860438549409665660280000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x44d 0x5 0x1505050505050504 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x44d, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup34
