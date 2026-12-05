import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup31
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 2 ∧ r.row.word = 0x1}) := [
  (280694021643288900, ⟨ThresholdRootedRow.ofMoment (r := 2) (k := 2) (by decide) 0x1 [(0x2, 43208), (0x3, 30786), (0x4, -43208), (0x5, -30786), (0xa, -46747), (0x14, 46747)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨2, 0x1, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup31
