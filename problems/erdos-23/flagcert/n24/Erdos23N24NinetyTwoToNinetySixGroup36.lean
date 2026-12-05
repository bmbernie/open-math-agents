import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup36
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 1 ∧ r.row.word = 0x0}) := [
  (3645751387101300, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, 11411), (0x1, 13659), (0x3, 11471), (0x8, -31818), (0x9, -52255), (0xa, 9108), (0xb, 20779), (0xe, -61906), (0x18, 17189), (0x19, 6797), (0x1b, 33462), (0x38, 488)], rfl, rfl⟩),
  (4868029095973200, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, 25219), (0x1, -12444), (0x3, -4952), (0x8, -25191), (0x9, -21175), (0xa, -4040), (0xb, 67401), (0xe, -51055), (0x18, -6218), (0x19, -1861), (0x1b, 26508), (0x38, -13819)], rfl, rfl⟩),
  (2060398215441000, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, -19004), (0x1, -1264), (0x3, 3612), (0x8, 24681), (0x9, 56083), (0xa, 19712), (0xb, -55586), (0xe, 38051), (0x18, -12964), (0x19, -16720), (0x1b, -9265), (0x38, 20250)], rfl, rfl⟩),
  (2206366337998800, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, -32125), (0x1, 24671), (0x3, 14436), (0x8, 20421), (0x9, 1673), (0xa, 20891), (0xb, -63453), (0xe, 13220), (0x18, 23465), (0x19, -24483), (0x1b, 39376), (0x38, -19830)], rfl, rfl⟩),
  (15110472670451100, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, 9117), (0x1, 3738), (0x3, -30756), (0x8, 22464), (0x9, 76539), (0xa, -33654), (0xb, -15055), (0xe, 18329), (0x18, -20227), (0x19, 18531), (0x1b, 7846), (0x38, -9214)], rfl, rfl⟩),
  (226923100117200, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, -17500), (0x1, -6972), (0x3, -20508), (0x8, 29970), (0x9, 44534), (0xa, -21242), (0xb, -678), (0xe, 61299), (0x18, 21822), (0x19, -26146), (0x1b, -28440), (0x38, -12851)], rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 1 ∧ r.row.word = 0x0}) := [
  (2807193428674200, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, -7439), (0x1, -15281), (0x3, 13229), (0x8, -27876), (0x9, -38041), (0xa, 21584), (0xb, 37406), (0xe, 18285), (0x18, 5235), (0x19, -10578), (0x1b, -65653), (0x38, 25747)], rfl, rfl⟩),
  (9142310891578500, ⟨ThresholdRootedRow.ofMoment (r := 3) (k := 1) (by decide) 0x0 [(0x0, 12396), (0x1, -28124), (0x3, -6859), (0x8, -6857), (0x9, -41638), (0xa, -4405), (0xb, 68863), (0xe, -3613), (0x18, 30611), (0x19, -26837), (0x1b, -26472), (0x38, -9740)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨1, 0x0, [part0, part6].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup36
