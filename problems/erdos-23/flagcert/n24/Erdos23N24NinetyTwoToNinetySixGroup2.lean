import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup2
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xc}) := [
  (812907739408071280050000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0xc, rfl, rfl⟩),
  (2193148533593051593020000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xc (-7) (fun p => (p.testBit 4).toNat), rfl, rfl⟩),
  (1738108540024285638825000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xc 0x3 0x1537153115311110 0x0, rfl, rfl⟩),
  (827161857524859005457000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xc [(0x1, -1169), (0x2, -11671), (0x3, 14293), (0x4, 11671), (0x5, -11691), (0x8, 1169), (0xa, 11691), (0xc, -14293), (0x11, 3262), (0x12, 32569), (0x13, 16631), (0x14, -32569), (0x15, -13603), (0x18, -3262), (0x1a, 13603), (0x1c, -16631), (0x21, 3262), (0x22, 32569), (0x23, 16631), (0x24, -32569), (0x25, -13603), (0x28, -3262), (0x2a, 13603), (0x2c, -16631), (0x31, 3578), (0x32, 35733), (0x33, -9965), (0x34, -35733), (0x35, 8151), (0x38, -3578), (0x3a, -8151), (0x3c, 9965)], rfl, rfl⟩),
  (214409256326767748169000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xc [(0x0, 38012), (0x1, -25375), (0x2, -25375), (0x3, -12999), (0x4, -25375), (0x5, -12999), (0x8, -25375), (0xa, -12999), (0xc, -12999), (0x10, -28578), (0x11, -461), (0x12, -461), (0x13, 6832), (0x14, -461), (0x15, 6832), (0x18, -461), (0x1a, 6832), (0x1c, 6832), (0x20, -28578), (0x21, -461), (0x22, -461), (0x23, 6832), (0x24, -461), (0x25, 6832), (0x28, -461), (0x2a, 6832), (0x2c, 6832), (0x30, 6132), (0x31, 28189), (0x32, 28189), (0x33, 4447), (0x34, 28189), (0x35, 4447), (0x38, 28189), (0x3a, 4447), (0x3c, 4447)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xc, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup2
