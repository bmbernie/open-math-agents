import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup18
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x45e}) := [
  (724475479052885036400000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x45e (-6) (fun p => (p.testBit 4).toNat), rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x45e, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup18
