import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup22
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4ec}) := [
  (3727229476827360762720000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ec (-5) (fun p => (p.testBit 3).toNat), rfl, rfl⟩),
  (862416758712635169120000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ec (-6) (fun p => (p.testBit 5).toNat), rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4ec, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup22
