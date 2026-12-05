import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup44
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 3 ∧ r.row.word = 0x1}) := [
  (399608406799288929, ⟨ThresholdRootedRow.ofMoment (r := 2) (k := 3) (by decide) 0x1 [(0x2, 36082), (0x3, 6982), (0x4, -36082), (0x5, -6982), (0xa, 20629), (0xb, 6147), (0xc, -20629), (0xd, -6147), (0x12, -15617), (0x18, 24924), (0x19, 11962), (0x1a, -28970), (0x1c, -2499), (0x1d, -4503), (0x24, 15617), (0x28, -24924), (0x29, -11962), (0x2a, 2499), (0x2b, 4503), (0x2c, 28970), (0x4a, 34426), (0x4c, -34426), (0x5a, -11264), (0x6c, 11264)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨3, 0x1, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup44
