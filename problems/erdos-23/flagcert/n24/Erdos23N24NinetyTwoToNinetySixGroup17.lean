import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup17
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x456}) := [
  (866251038051469002240000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x456 (-4) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (489879799925048739360000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x456 (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (334594590259074647040000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x456 (-6) (fun p => (p.testBit 4).toNat), rfl, rfl⟩),
  (1283384338719623970984000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x456 [(0x0, 7879), (0x1, 11739), (0x2, -1448), (0x3, 342), (0x4, 2390), (0x8, 1606), (0x9, -6195), (0xc, -5165), (0x10, -10178), (0x12, -27150), (0x14, 32352), (0x18, -11130), (0x1c, 34797), (0x20, -10178), (0x22, -27150), (0x24, 32352), (0x28, -11130), (0x2c, 34797), (0x30, -5694), (0x32, 28114), (0x34, -12974), (0x38, -4285), (0x3c, -47656)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x456, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup17
