import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup15
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x1e}) := [
  (1440302286286910041380000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x1e (-5) (fun p => (p.testBit 0).toNat), rfl, rfl⟩),
  (80337261239600923750500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x1e [(0x0, 10982), (0x1, -8629), (0x2, -8629), (0x3, -15182), (0x4, -8629), (0x8, -8629), (0xc, -15182), (0x10, 52182), (0x11, 13162), (0x12, 13162), (0x13, -17176), (0x14, 13162), (0x18, 13162), (0x1c, -17176), (0x20, 52182), (0x21, 13162), (0x22, 13162), (0x23, -17176), (0x24, 13162), (0x28, 13162), (0x2c, -17176), (0x30, -20063), (0x31, 13237), (0x32, 13237), (0x33, 1621), (0x34, 13237), (0x38, 13237), (0x3c, 1621)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x1e, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup15
