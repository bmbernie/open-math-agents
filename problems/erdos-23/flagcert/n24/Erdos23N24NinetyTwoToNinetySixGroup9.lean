import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4ac}) := [
  (505214738187314435280000000000000, ⟨ThresholdRootedRow.ofLower (k := 6) (by decide) 0x4ac, rfl, rfl⟩),
  (8244647757613676566080000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ac (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (1181790053714681832960000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x4ac (-6) (fun p => (p.testBit 4).toNat), rfl, rfl⟩),
  (648155022431619142440000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4ac 0x3c 0x40002042f 0x0, rfl, rfl⟩),
  (272781037484862795504000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x1, 22355), (0x2, -22355), (0x4, 42001), (0x5, -21128), (0x8, -42001), (0xa, 21128), (0x10, -5060), (0x11, -13119), (0x14, 42075), (0x15, 17405), (0x18, 4131), (0x20, 5060), (0x22, 13119), (0x24, -4131), (0x28, -42075), (0x2a, -17405), (0x34, 1342), (0x38, -1342)], rfl, rfl⟩),
  (800638776840643808760000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x4ac 0x3c 0x100040002042f 0x0, rfl, rfl⟩)
]

def part6 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x4ac}) := [
  (1137317473926365905404000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x1, 15813), (0x2, -15813), (0x4, 6052), (0x5, 9940), (0x8, -6052), (0xa, -9940), (0x10, 3001), (0x11, 16801), (0x14, 35400), (0x15, 48612), (0x18, 5663), (0x20, -3001), (0x22, -16801), (0x24, -5663), (0x28, -35400), (0x2a, -48612), (0x34, -25980), (0x38, 25980)], rfl, rfl⟩),
  (258538859980834874364000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x0, 13413), (0x1, 24229), (0x2, 24229), (0x3, 28499), (0x4, 4556), (0x5, -14349), (0x8, 4556), (0xa, -14349), (0x10, 31429), (0x11, 2244), (0x14, 2263), (0x15, 1991), (0x18, 2852), (0x20, 31429), (0x22, 2244), (0x24, 2852), (0x28, 2263), (0x2a, 1991), (0x30, -38021), (0x34, -44243), (0x38, -44243)], rfl, rfl⟩),
  (809280163330986775428000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x1, -11876), (0x2, 11876), (0x4, -16138), (0x5, -10024), (0x8, 16138), (0xa, 10024), (0x10, 32388), (0x11, -3785), (0x14, 984), (0x15, 38124), (0x18, 3098), (0x20, -32388), (0x22, 3785), (0x24, -3098), (0x28, -984), (0x2a, -38124), (0x34, -44393), (0x38, 44393)], rfl, rfl⟩),
  (677160374543524616976000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x0, 40934), (0x1, 6989), (0x2, 6989), (0x3, -3883), (0x4, -6656), (0x5, -28968), (0x8, -6656), (0xa, -28968), (0x10, 12570), (0x11, 29616), (0x14, 32506), (0x15, -23016), (0x18, 2989), (0x20, 12570), (0x22, 29616), (0x24, 2989), (0x28, 32506), (0x2a, -23016), (0x30, -34038), (0x34, -3550), (0x38, -3550)], rfl, rfl⟩),
  (288590584867172504532000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x4ac [(0x1, 34032), (0x2, -34032), (0x4, 22745), (0x5, 15820), (0x8, -22745), (0xa, -15820), (0x10, -25561), (0x11, 3930), (0x14, 9174), (0x15, 37028), (0x18, -29170), (0x20, 25561), (0x22, -3930), (0x24, 29170), (0x28, -9174), (0x2a, -37028), (0x34, -9962), (0x38, 9962)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x4ac, [part0, part6].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup9
