import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup6
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x56}) := [
  (2112171866838678118320000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x56, rfl, rfl⟩),
  (6342681047207516051040000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x56 (-6) (fun p => (p.testBit 3).toNat), rfl, rfl⟩),
  (10586300628936557448000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x56 [(0x0, -7772), (0x1, -5280), (0x2, -5280), (0x3, 6050), (0x4, -14952), (0x8, -13181), (0x9, -19838), (0xc, 35567), (0x10, -13181), (0x12, -19838), (0x14, 35567), (0x18, 2956), (0x1c, 11502), (0x20, -2811), (0x21, 17210), (0x22, 17210), (0x23, -7698), (0x24, 24945), (0x28, -35884), (0x29, 18303), (0x2c, 12369), (0x30, -35884), (0x32, 18303), (0x34, 12369), (0x38, 18002), (0x3c, -25706)], rfl, rfl⟩),
  (102344793883896217500000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x56 [(0x0, -1697), (0x1, 29416), (0x2, 29416), (0x3, 6352), (0x4, -11888), (0x8, -17119), (0x9, -12399), (0xc, 21669), (0x10, -17119), (0x12, -12399), (0x14, 21669), (0x18, 17113), (0x1c, -24852), (0x20, 15241), (0x21, 2751), (0x22, 2751), (0x23, 16684), (0x24, 5751), (0x28, -31504), (0x29, -684), (0x2c, 24283), (0x30, -31504), (0x32, -684), (0x34, 24283), (0x38, -6775), (0x3c, -39643)], rfl, rfl⟩),
  (268296557698281397824000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x56 [(0x1, 4939), (0x2, -4939), (0x8, 6161), (0x9, -3255), (0xc, 46838), (0x10, -6161), (0x12, 3255), (0x14, -46838), (0x21, -17558), (0x22, 17558), (0x28, 24999), (0x29, 30627), (0x2c, -29360), (0x30, -24999), (0x32, -30627), (0x34, 29360)], rfl, rfl⟩),
  (1074762266255246629368000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x56 [(0x0, -2311), (0x1, 18827), (0x2, 18827), (0x3, -29023), (0x4, -19353), (0x8, 1021), (0x9, 2526), (0xc, 15640), (0x10, 1021), (0x12, 2526), (0x14, 15640), (0x18, 28632), (0x1c, -46871), (0x20, 42583), (0x21, -2860), (0x22, -2860), (0x23, 14186), (0x24, 21881), (0x28, -25371), (0x29, -5162), (0x2c, 14742), (0x30, -25371), (0x32, -5162), (0x34, 14742), (0x38, 13093), (0x3c, -9577)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x56, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup6
