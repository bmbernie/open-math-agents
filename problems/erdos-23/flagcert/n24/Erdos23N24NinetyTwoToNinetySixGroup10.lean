import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup10
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xce0}) := [
  (27353445447072022740000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0xce0, rfl, rfl⟩),
  (640050013698282394515000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce0 0x7 0x111011101110700 0x0, rfl, rfl⟩),
  (172909008215435429091000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x5, -13970), (0x6, -13970), (0x7, -45932), (0x9, 13970), (0xa, 13970), (0xb, 45932), (0x14, 13970), (0x18, -13970), (0x24, 13970), (0x28, -13970), (0x34, 45932), (0x38, -45932)], rfl, rfl⟩),
  (121541641440478223926500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x1, 1248), (0x2, -1248), (0x5, 758), (0x6, -758), (0x9, 758), (0xa, -758), (0x10, 53620), (0x14, 32574), (0x18, 32574), (0x20, -53620), (0x24, -32574), (0x28, -32574)], rfl, rfl⟩),
  (54036588567586503879000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x0, -47586), (0x1, -6066), (0x2, -6066), (0x3, 23295), (0x4, -19822), (0x5, -18750), (0x6, -18750), (0x7, 26948), (0x8, -19822), (0x9, -18750), (0xa, -18750), (0xb, 26948), (0x10, -6066), (0x14, -18750), (0x18, -18750), (0x20, -6066), (0x24, -18750), (0x28, -18750), (0x30, 23295), (0x34, 26948), (0x38, 26948)], rfl, rfl⟩),
  (143852688590148073998000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x4, -6001), (0x5, 33758), (0x6, 33758), (0x7, -14239), (0x8, 6001), (0x9, -33758), (0xa, -33758), (0xb, 14239), (0x14, 33758), (0x18, -33758), (0x24, 33758), (0x28, -33758), (0x34, -14239), (0x38, 14239)], rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xce0}) := [
  (32743469940438621672000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x4, -33341), (0x5, 31171), (0x6, 31171), (0x7, -958), (0x8, 33341), (0x9, -31171), (0xa, -31171), (0xb, 958), (0x14, 31171), (0x18, -31171), (0x24, 31171), (0x28, -31171), (0x34, -958), (0x38, 958)], rfl, rfl⟩),
  (376873489557681634287000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x5, 35200), (0x6, 35200), (0x7, -4680), (0x9, -35200), (0xa, -35200), (0xb, 4680), (0x14, -35200), (0x18, 35200), (0x24, -35200), (0x28, 35200), (0x34, 4680), (0x38, -4680)], rfl, rfl⟩),
  (184415503284894555135000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xce0 0xb 0x11001100110071 0x0, rfl, rfl⟩),
  (292354876809339362865000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x4, 16354), (0x5, -13188), (0x6, -13188), (0x7, 44927), (0x8, -16354), (0x9, 13188), (0xa, 13188), (0xb, -44927), (0x14, -13188), (0x18, 13188), (0x24, -13188), (0x28, 13188), (0x34, 44927), (0x38, -44927)], rfl, rfl⟩),
  (166841309495327682946500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x0, -65910), (0x1, -19259), (0x2, -19259), (0x3, 19634), (0x4, -14628), (0x5, -3594), (0x6, -3594), (0x7, 26786), (0x8, -14628), (0x9, -3594), (0xa, -3594), (0xb, 26786), (0x10, -19259), (0x14, -3594), (0x18, -3594), (0x20, -19259), (0x24, -3594), (0x28, -3594), (0x30, 19634), (0x34, 26786), (0x38, 26786)], rfl, rfl⟩),
  (368770599402336922675500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x5, -23334), (0x6, -23334), (0x7, -37564), (0x9, 23334), (0xa, 23334), (0xb, 37564), (0x14, 23334), (0x18, -23334), (0x24, 23334), (0x28, -23334), (0x34, 37564), (0x38, -37564)], rfl, rfl⟩)
]

def part12 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xce0}) := [
  (50089891494612975390000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x1, -9097), (0x2, -9097), (0x3, -69123), (0x5, -3593), (0x6, -3593), (0x7, -1553), (0x9, -3593), (0xa, -3593), (0xb, -1553), (0x10, 9097), (0x14, 3593), (0x18, 3593), (0x20, 9097), (0x24, 3593), (0x28, 3593), (0x30, 69123), (0x34, 1553), (0x38, 1553)], rfl, rfl⟩),
  (303504481342630057644000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x0, 51359), (0x1, 30393), (0x2, 30393), (0x3, -28751), (0x4, -7824), (0x5, 4886), (0x6, 4886), (0x7, -20619), (0x8, -7824), (0x9, 4886), (0xa, 4886), (0xb, -20619), (0x10, 30393), (0x14, 4886), (0x18, 4886), (0x20, 30393), (0x24, 4886), (0x28, 4886), (0x30, -28751), (0x34, -20619), (0x38, -20619)], rfl, rfl⟩),
  (96010121177566079368500, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xce0 [(0x1, -19693), (0x2, -19693), (0x3, -57556), (0x5, -8763), (0x6, -8763), (0x7, -17385), (0x9, -8763), (0xa, -8763), (0xb, -17385), (0x10, 19693), (0x14, 8763), (0x18, 8763), (0x20, 19693), (0x24, 8763), (0x28, 8763), (0x30, 57556), (0x34, 17385), (0x38, 17385)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xce0, [part0, part6, part12].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup10
