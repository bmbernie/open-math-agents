import ThresholdCutGroups

namespace Erdos23N24NinetyTwoToNinetySixGroup21
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def part0 : List (ℕ × {r : ThresholdRootedRow 24 8 92 96 48 //
    r.row.rootOrder = 6 ∧ r.row.word = 0xde}) := [
  (517402581814120574880000000000000, ⟨ThresholdRootedRow.ofIntegerProfileGap (k := 6) (by decide) 0xde (-5) (fun p => (p.testBit 2).toNat), rfl, rfl⟩),
  (11013538075443385020000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xde 0x3 0x1111111111111110 0x0, rfl, rfl⟩),
  (6987512887625910486000, ⟨ThresholdRootedRow.ofCompactMomentOne (k := 6) (by decide) 0xde [(0x0, -12244), (0x1, -6490), (0x2, -6490), (0x3, -5100), (0x4, -18082), (0x8, -18082), (0xc, 1184), (0x10, -18082), (0x14, 1184), (0x18, 1184), (0x1c, -72278), (0x20, 17858), (0x21, 20649), (0x22, 20649), (0x23, 12393), (0x24, 1030), (0x28, 1030), (0x2c, 23362), (0x30, 1030), (0x34, 23362), (0x38, 23362), (0x3c, 23769)], rfl, rfl⟩),
  (707944493833402712040000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xde 0x23 0x1000000011111111 0x0, rfl, rfl⟩),
  (47765516484303151380000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xde 0x3c 0x1011f 0x0, rfl, rfl⟩),
  (166655117502467484660000000000000, ⟨ThresholdRootedRow.ofCut (k := 6) (by decide) (by decide) 0xde 0x3 0x1111111011111110 0x0, rfl, rfl⟩)
]

def data : ThresholdRootedGroup 24 8 92 96 48 :=
  ⟨6, 0xde, [part0].flatten⟩

end Erdos23N24NinetyTwoToNinetySixGroup21
