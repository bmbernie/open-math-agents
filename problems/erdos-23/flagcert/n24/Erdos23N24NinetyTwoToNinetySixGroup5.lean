import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup5
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4d}) := [
  (804996269632122044400000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x4d, rfl, rfl⟩),
  (7492377946457577206880000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4d (-6) (fun p => (p.testBit 3).toNat), rfl, rfl⟩),
  (2146582982031282194400000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4d 0x1 0x1515153515141410 0x0, rfl, rfl⟩),
  (449609598716616870840000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4d 0x23 0x1111110015111131 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4d, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup5
