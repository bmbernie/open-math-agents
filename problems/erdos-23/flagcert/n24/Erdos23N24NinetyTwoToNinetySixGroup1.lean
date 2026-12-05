import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup1
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x1}) := [
  (351129721808425585410000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x1, rfl, rfl⟩),
  (417711682186619186520000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x1 (-7) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (181739538476058921435000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x1 0x3f 0x100010117 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x1, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup1
