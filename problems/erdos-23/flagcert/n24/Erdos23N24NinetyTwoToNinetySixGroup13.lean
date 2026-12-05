import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup13
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xb}) := [
  (552889354574604136320000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xb (-6) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (186517127119663410840000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xb 0x3e 0x200020117 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xb, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup13
