import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup20
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x49e}) := [
  (601028469962384143680000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x49e (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (5771580175430397100080000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x49e (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x49e, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup20
