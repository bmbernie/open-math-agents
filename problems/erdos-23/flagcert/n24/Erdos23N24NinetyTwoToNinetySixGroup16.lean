import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup16
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0x5e}) := [
  (745298166061975458240000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x5e (-5) (fun p => (p.testBit 1).toNat), rfl, rfl⟩),
  (1818339589639594929600000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0x5e (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (18165117927860331120000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x5e 0x2d 0x500041115000d 0x0, rfl, rfl⟩),
  (2542752931523433662880000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0x5e 0x3 0x1115111311111110 0x0, rfl, rfl⟩),
  (24687190116080753184000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0x5e [(0x0, 29186), (0x1, 1251), (0x2, 13188), (0x3, 45714), (0x4, 2277), (0x8, 2277), (0xc, -23418), (0x10, 33218), (0x12, -447), (0x14, -3096), (0x18, -3096), (0x1c, -12158), (0x20, 3991), (0x21, 24852), (0x22, -1126), (0x23, -41233), (0x24, 4943), (0x28, 4943), (0x2c, -21552), (0x30, -1960), (0x32, 27957), (0x34, -19002), (0x38, -19002), (0x3c, -26413)], rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0x5e, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup16
