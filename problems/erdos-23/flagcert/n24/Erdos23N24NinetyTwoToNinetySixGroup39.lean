import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup39
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 3 ∧ r.row.word = 0x3}) := [
  (21945754357433957853, ⟨ThresholdRootedRow.ofMoment (r := 2) (k := 3) (by decide) 0x3 [(0x4, -971), (0x5, 392), (0x8, 971), (0x9, -392), (0x14, -34254), (0x15, -21231), (0x18, 34254), (0x19, 21231), (0x24, 3334), (0x2c, 57997), (0x48, -3334), (0x4c, -57997)], rfl, rfl⟩),
  (54489978316124601327, ⟨ThresholdRootedRow.ofMoment (r := 2) (k := 3) (by decide) 0x3 [(0x0, 34050), (0x1, 22185), (0x2, -2139), (0x3, -19161), (0x4, -677), (0x5, 312), (0x8, -677), (0x9, 312), (0xc, -20541), (0xd, -32296), (0x12, -21136), (0x14, 24928), (0x15, -11019), (0x18, 24928), (0x19, -11019), (0x1c, 27983), (0x1d, 20353), (0x24, -29159), (0x28, 37958), (0x29, -3137), (0x2c, -2152), (0x48, -29159), (0x4c, -2152), (0x6c, 14848)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨3, 0x3, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup39
