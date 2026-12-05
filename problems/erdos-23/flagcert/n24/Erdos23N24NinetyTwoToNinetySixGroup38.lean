import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup38
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xd70}) := [
  (771456131995111896102000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xd70 [(0x1, -21402), (0x2, -21402), (0x3, -20634), (0x4, -21402), (0x5, -20634), (0x6, -20634), (0x7, -48462), (0x8, 21402), (0x10, 21402), (0x18, 20634), (0x20, 21402), (0x28, 20634), (0x30, 20634), (0x38, 48462)], rfl, rfl⟩),
  (39940402034893520160000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xd70 [(0x1, 18156), (0x2, 18156), (0x3, 27229), (0x4, 18156), (0x5, 27229), (0x6, 27229), (0x7, 42270), (0x8, -18156), (0x10, -18156), (0x18, -27229), (0x20, -18156), (0x28, -27229), (0x30, -27229), (0x38, -42270)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xd70, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup38
