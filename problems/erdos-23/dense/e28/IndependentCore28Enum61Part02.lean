import IndependentCore28Enum61Part01
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub142 : enumerate (coreTypes.drop 4) 12 46 55 4 3 = [unpack 20 1048992, unpack 20 16777617] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 0 = [unpack 20 1048992] := by
    have h : 0*4 ≤ 46 ∧ 0*4 ≤ 55 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 12 46 55 4 3).map (0::·) = [unpack 20 1048992]
    rw [sub139]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 1 = [unpack 20 16777617] := by
    have h : 1*4 ≤ 46 ∧ 1*4 ≤ 55 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 11 42 51 2 3).map (1::·) = [unpack 20 16777617]
    rw [sub140]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 2 = [] := by
    have h : 2*4 ≤ 46 ∧ 2*4 ≤ 55 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 38 47 0 3).map (2::·) = []
    rw [sub141]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 3 = [] := by
    have h : ¬ (3*4 ≤ 46 ∧ 3*4 ≤ 55 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 4 = [] := by
    have h : ¬ (4*4 ≤ 46 ∧ 4*4 ≤ 55 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 5 = [] := by
    have h : ¬ (5*4 ≤ 46 ∧ 5*4 ≤ 55 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 6 = [] := by
    have h : ¬ (6*4 ≤ 46 ∧ 6*4 ≤ 55 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 7 = [] := by
    have h : ¬ (7*4 ≤ 46 ∧ 7*4 ≤ 55 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 8 = [] := by
    have h : ¬ (8*4 ≤ 46 ∧ 8*4 ≤ 55 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 9 = [] := by
    have h : ¬ (9*4 ≤ 46 ∧ 9*4 ≤ 55 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 10 = [] := by
    have h : ¬ (10*4 ≤ 46 ∧ 10*4 ≤ 55 ∧ 10*slack (4,4) ≤ 4 ∧ 10*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 11 = [] := by
    have h : ¬ (11*4 ≤ 46 ∧ 11*4 ≤ 55 ∧ 11*slack (4,4) ≤ 4 ∧ 11*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3 12 = [] := by
    have h : ¬ (12*4 ≤ 46 ∧ 12*4 ≤ 55 ∧ 12*slack (4,4) ≤ 4 ∧ 12*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 12 46 55 4 3 = [unpack 20 1048992, unpack 20 16777617]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 12 46 55 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 12 46 55 4 3) = [unpack 20 1048992, unpack 20 16777617]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub143 : enumerate (coreTypes.drop 4) 11 42 52 2 3 = [unpack 20 268435856] := by decide +kernel

theorem sub144 : enumerate (coreTypes.drop 4) 10 38 49 0 3 = [] := by decide +kernel

theorem sub145 : enumerate (coreTypes.drop 3) 12 46 55 4 3 = [unpack 21 16783872, unpack 21 268441872, unpack 21 4294973697] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 0 = [unpack 21 16783872, unpack 21 268441872] := by
    have h : 0*4 ≤ 46 ∧ 0*3 ≤ 55 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 12 46 55 4 3).map (0::·) = [unpack 21 16783872, unpack 21 268441872]
    rw [sub142]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 1 = [unpack 21 4294973697] := by
    have h : 1*4 ≤ 46 ∧ 1*3 ≤ 55 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 42 52 2 3).map (1::·) = [unpack 21 4294973697]
    rw [sub143]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 2 = [] := by
    have h : 2*4 ≤ 46 ∧ 2*3 ≤ 55 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 38 49 0 3).map (2::·) = []
    rw [sub144]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 3 = [] := by
    have h : ¬ (3*4 ≤ 46 ∧ 3*3 ≤ 55 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 4 = [] := by
    have h : ¬ (4*4 ≤ 46 ∧ 4*3 ≤ 55 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 5 = [] := by
    have h : ¬ (5*4 ≤ 46 ∧ 5*3 ≤ 55 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 6 = [] := by
    have h : ¬ (6*4 ≤ 46 ∧ 6*3 ≤ 55 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 7 = [] := by
    have h : ¬ (7*4 ≤ 46 ∧ 7*3 ≤ 55 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 8 = [] := by
    have h : ¬ (8*4 ≤ 46 ∧ 8*3 ≤ 55 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 9 = [] := by
    have h : ¬ (9*4 ≤ 46 ∧ 9*3 ≤ 55 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 10 = [] := by
    have h : ¬ (10*4 ≤ 46 ∧ 10*3 ≤ 55 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 11 = [] := by
    have h : ¬ (11*4 ≤ 46 ∧ 11*3 ≤ 55 ∧ 11*slack (4,3) ≤ 4 ∧ 11*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3 12 = [] := by
    have h : ¬ (12*4 ≤ 46 ∧ 12*3 ≤ 55 ∧ 12*slack (4,3) ≤ 4 ∧ 12*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 12 46 55 4 3 = [unpack 21 16783872, unpack 21 268441872, unpack 21 4294973697]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 12 46 55 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 12 46 55 4 3) = [unpack 21 16783872, unpack 21 268441872, unpack 21 4294973697]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub146 : enumerate (coreTypes.drop 5) 11 42 53 4 3 = [unpack 19 1052681, unpack 19 16777481] := by decide +kernel

theorem sub147 : enumerate (coreTypes.drop 5) 10 38 49 2 3 = [] := by decide +kernel

theorem sub148 : enumerate (coreTypes.drop 5) 9 34 45 0 3 = [unpack 19 2097159] := by decide +kernel

theorem sub149 : enumerate (coreTypes.drop 4) 11 42 53 4 3 = [unpack 20 16842896, unpack 20 268439696, unpack 20 33554546] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 0 = [unpack 20 16842896, unpack 20 268439696] := by
    have h : 0*4 ≤ 42 ∧ 0*4 ≤ 53 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 11 42 53 4 3).map (0::·) = [unpack 20 16842896, unpack 20 268439696]
    rw [sub146]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 1 = [] := by
    have h : 1*4 ≤ 42 ∧ 1*4 ≤ 53 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 38 49 2 3).map (1::·) = []
    rw [sub147]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 2 = [unpack 20 33554546] := by
    have h : 2*4 ≤ 42 ∧ 2*4 ≤ 53 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 34 45 0 3).map (2::·) = [unpack 20 33554546]
    rw [sub148]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 3 = [] := by
    have h : ¬ (3*4 ≤ 42 ∧ 3*4 ≤ 53 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 4 = [] := by
    have h : ¬ (4*4 ≤ 42 ∧ 4*4 ≤ 53 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 5 = [] := by
    have h : ¬ (5*4 ≤ 42 ∧ 5*4 ≤ 53 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 6 = [] := by
    have h : ¬ (6*4 ≤ 42 ∧ 6*4 ≤ 53 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 7 = [] := by
    have h : ¬ (7*4 ≤ 42 ∧ 7*4 ≤ 53 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 8 = [] := by
    have h : ¬ (8*4 ≤ 42 ∧ 8*4 ≤ 53 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 9 = [] := by
    have h : ¬ (9*4 ≤ 42 ∧ 9*4 ≤ 53 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 10 = [] := by
    have h : ¬ (10*4 ≤ 42 ∧ 10*4 ≤ 53 ∧ 10*slack (4,4) ≤ 4 ∧ 10*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3 11 = [] := by
    have h : ¬ (11*4 ≤ 42 ∧ 11*4 ≤ 53 ∧ 11*slack (4,4) ≤ 4 ∧ 11*five (4,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 11 42 53 4 3 = [unpack 20 16842896, unpack 20 268439696, unpack 20 33554546]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 11 42 53 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 11 42 53 4 3) = [unpack 20 16842896, unpack 20 268439696, unpack 20 33554546]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub150 : enumerate (coreTypes.drop 4) 10 38 50 2 3 = [unpack 20 33554560] := by decide +kernel

theorem sub151 : enumerate (coreTypes.drop 4) 9 34 47 0 3 = [] := by decide +kernel

theorem sub152 : enumerate (coreTypes.drop 3) 11 42 53 4 3 = [unpack 21 269486336, unpack 21 4295035136, unpack 21 536872736, unpack 21 536872961] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 0 = [unpack 21 269486336, unpack 21 4295035136, unpack 21 536872736] := by
    have h : 0*4 ≤ 42 ∧ 0*3 ≤ 53 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 42 53 4 3).map (0::·) = [unpack 21 269486336, unpack 21 4295035136, unpack 21 536872736]
    rw [sub149]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 1 = [unpack 21 536872961] := by
    have h : 1*4 ≤ 42 ∧ 1*3 ≤ 53 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 38 50 2 3).map (1::·) = [unpack 21 536872961]
    rw [sub150]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 2 = [] := by
    have h : 2*4 ≤ 42 ∧ 2*3 ≤ 53 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 34 47 0 3).map (2::·) = []
    rw [sub151]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 3 = [] := by
    have h : ¬ (3*4 ≤ 42 ∧ 3*3 ≤ 53 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 4 = [] := by
    have h : ¬ (4*4 ≤ 42 ∧ 4*3 ≤ 53 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 5 = [] := by
    have h : ¬ (5*4 ≤ 42 ∧ 5*3 ≤ 53 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 6 = [] := by
    have h : ¬ (6*4 ≤ 42 ∧ 6*3 ≤ 53 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 7 = [] := by
    have h : ¬ (7*4 ≤ 42 ∧ 7*3 ≤ 53 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 8 = [] := by
    have h : ¬ (8*4 ≤ 42 ∧ 8*3 ≤ 53 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 9 = [] := by
    have h : ¬ (9*4 ≤ 42 ∧ 9*3 ≤ 53 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 10 = [] := by
    have h : ¬ (10*4 ≤ 42 ∧ 10*3 ≤ 53 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3 11 = [] := by
    have h : ¬ (11*4 ≤ 42 ∧ 11*3 ≤ 53 ∧ 11*slack (4,3) ≤ 4 ∧ 11*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 42 53 4 3 = [unpack 21 269486336, unpack 21 4295035136, unpack 21 536872736, unpack 21 536872961]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 42 53 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 42 53 4 3) = [unpack 21 269486336, unpack 21 4295035136, unpack 21 536872736, unpack 21 536872961]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub153 : enumerate (coreTypes.drop 3) 10 38 51 4 3 = [unpack 21 4563404800, unpack 21 8589936400] := by decide +kernel

theorem sub154 : enumerate (coreTypes.drop 3) 9 34 49 4 3 = [] := by decide +kernel

theorem sub155 : enumerate (coreTypes.drop 3) 8 30 47 4 3 = [] := by decide +kernel

theorem sub156 : enumerate (coreTypes.drop 3) 7 26 45 4 3 = [] := by decide +kernel

theorem sub157 : enumerate (coreTypes.drop 3) 6 22 43 4 3 = [] := by decide +kernel

theorem sub158 : enumerate (coreTypes.drop 3) 5 18 41 4 3 = [] := by decide +kernel

theorem sub159 : enumerate (coreTypes.drop 3) 4 14 39 4 3 = [] := by decide +kernel

theorem sub160 : enumerate (coreTypes.drop 3) 3 10 37 4 3 = [] := by decide +kernel

theorem sub161 : enumerate (coreTypes.drop 3) 2 6 35 4 3 = [] := by decide +kernel

theorem sub162 : enumerate (coreTypes.drop 3) 1 2 33 4 3 = [] := by decide +kernel

theorem sub163 : enumerate (coreTypes.drop 2) 12 46 55 4 3 = [unpack 22 268541952, unpack 22 4295069952, unpack 22 68719579152, unpack 22 4311781377, unpack 22 68720562177, unpack 22 8589963777, unpack 22 8589967377, unpack 22 73014476802, unpack 22 137438982402] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 0 = [unpack 22 268541952, unpack 22 4295069952, unpack 22 68719579152] := by
    have h : 0*4 ≤ 46 ∧ 0*2 ≤ 55 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 46 55 4 3).map (0::·) = [unpack 22 268541952, unpack 22 4295069952, unpack 22 68719579152]
    rw [sub145]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 1 = [unpack 22 4311781377, unpack 22 68720562177, unpack 22 8589963777, unpack 22 8589967377] := by
    have h : 1*4 ≤ 46 ∧ 1*2 ≤ 55 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 42 53 4 3).map (1::·) = [unpack 22 4311781377, unpack 22 68720562177, unpack 22 8589963777, unpack 22 8589967377]
    rw [sub152]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 2 = [unpack 22 73014476802, unpack 22 137438982402] := by
    have h : 2*4 ≤ 46 ∧ 2*2 ≤ 55 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 38 51 4 3).map (2::·) = [unpack 22 73014476802, unpack 22 137438982402]
    rw [sub153]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 3 = [] := by
    have h : 3*4 ≤ 46 ∧ 3*2 ≤ 55 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 34 49 4 3).map (3::·) = []
    rw [sub154]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 4 = [] := by
    have h : 4*4 ≤ 46 ∧ 4*2 ≤ 55 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 30 47 4 3).map (4::·) = []
    rw [sub155]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 5 = [] := by
    have h : 5*4 ≤ 46 ∧ 5*2 ≤ 55 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 26 45 4 3).map (5::·) = []
    rw [sub156]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 6 = [] := by
    have h : 6*4 ≤ 46 ∧ 6*2 ≤ 55 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 22 43 4 3).map (6::·) = []
    rw [sub157]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 7 = [] := by
    have h : 7*4 ≤ 46 ∧ 7*2 ≤ 55 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 18 41 4 3).map (7::·) = []
    rw [sub158]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 8 = [] := by
    have h : 8*4 ≤ 46 ∧ 8*2 ≤ 55 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 14 39 4 3).map (8::·) = []
    rw [sub159]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 9 = [] := by
    have h : 9*4 ≤ 46 ∧ 9*2 ≤ 55 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 10 37 4 3).map (9::·) = []
    rw [sub160]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 10 = [] := by
    have h : 10*4 ≤ 46 ∧ 10*2 ≤ 55 ∧ 10*slack (4,2) ≤ 4 ∧ 10*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 6 35 4 3).map (10::·) = []
    rw [sub161]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 11 = [] := by
    have h : 11*4 ≤ 46 ∧ 11*2 ≤ 55 ∧ 11*slack (4,2) ≤ 4 ∧ 11*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 2 33 4 3).map (11::·) = []
    rw [sub162]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3 12 = [] := by
    have h : ¬ (12*4 ≤ 46 ∧ 12*2 ≤ 55 ∧ 12*slack (4,2) ≤ 4 ∧ 12*five (4,2) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 12 46 55 4 3 = [unpack 22 268541952, unpack 22 4295069952, unpack 22 68719579152, unpack 22 4311781377, unpack 22 68720562177, unpack 22 8589963777, unpack 22 8589967377, unpack 22 73014476802, unpack 22 137438982402]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 12 46 55 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 12 46 55 4 3) = [unpack 22 268541952, unpack 22 4295069952, unpack 22 68719579152, unpack 22 4311781377, unpack 22 68720562177, unpack 22 8589963777, unpack 22 8589967377, unpack 22 73014476802, unpack 22 137438982402]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub164 : enumerate (coreTypes.drop 5) 11 41 51 3 2 = [unpack 19 2097176] := by decide +kernel

theorem sub165 : enumerate (coreTypes.drop 5) 10 37 47 1 2 = [unpack 19 17825815] := by decide +kernel

theorem sub166 : enumerate (coreTypes.drop 4) 11 41 51 3 2 = [unpack 20 33554816, unpack 20 285213041] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 0 = [unpack 20 33554816] := by
    have h : 0*4 ≤ 41 ∧ 0*4 ≤ 51 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 11 41 51 3 2).map (0::·) = [unpack 20 33554816]
    rw [sub164]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 1 = [unpack 20 285213041] := by
    have h : 1*4 ≤ 41 ∧ 1*4 ≤ 51 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 37 47 1 2).map (1::·) = [unpack 20 285213041]
    rw [sub165]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 2 = [] := by
    have h : ¬ (2*4 ≤ 41 ∧ 2*4 ≤ 51 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 3 = [] := by
    have h : ¬ (3*4 ≤ 41 ∧ 3*4 ≤ 51 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 4 = [] := by
    have h : ¬ (4*4 ≤ 41 ∧ 4*4 ≤ 51 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 5 = [] := by
    have h : ¬ (5*4 ≤ 41 ∧ 5*4 ≤ 51 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 6 = [] := by
    have h : ¬ (6*4 ≤ 41 ∧ 6*4 ≤ 51 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 7 = [] := by
    have h : ¬ (7*4 ≤ 41 ∧ 7*4 ≤ 51 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 8 = [] := by
    have h : ¬ (8*4 ≤ 41 ∧ 8*4 ≤ 51 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 9 = [] := by
    have h : ¬ (9*4 ≤ 41 ∧ 9*4 ≤ 51 ∧ 9*slack (4,4) ≤ 3 ∧ 9*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 10 = [] := by
    have h : ¬ (10*4 ≤ 41 ∧ 10*4 ≤ 51 ∧ 10*slack (4,4) ≤ 3 ∧ 10*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*4 ≤ 51 ∧ 11*slack (4,4) ≤ 3 ∧ 11*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 11 41 51 3 2 = [unpack 20 33554816, unpack 20 285213041]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 11 41 51 3 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 11 41 51 3 2) = [unpack 20 33554816, unpack 20 285213041]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub167 : enumerate (coreTypes.drop 4) 10 37 48 1 2 = [] := by decide +kernel

theorem sub168 : enumerate (coreTypes.drop 3) 11 41 51 3 2 = [unpack 21 536877056, unpack 21 4563408656] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 0 = [unpack 21 536877056, unpack 21 4563408656] := by
    have h : 0*4 ≤ 41 ∧ 0*3 ≤ 51 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 41 51 3 2).map (0::·) = [unpack 21 536877056, unpack 21 4563408656]
    rw [sub166]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 1 = [] := by
    have h : 1*4 ≤ 41 ∧ 1*3 ≤ 51 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 48 1 2).map (1::·) = []
    rw [sub167]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 2 = [] := by
    have h : ¬ (2*4 ≤ 41 ∧ 2*3 ≤ 51 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 3 = [] := by
    have h : ¬ (3*4 ≤ 41 ∧ 3*3 ≤ 51 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 4 = [] := by
    have h : ¬ (4*4 ≤ 41 ∧ 4*3 ≤ 51 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 5 = [] := by
    have h : ¬ (5*4 ≤ 41 ∧ 5*3 ≤ 51 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 6 = [] := by
    have h : ¬ (6*4 ≤ 41 ∧ 6*3 ≤ 51 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 7 = [] := by
    have h : ¬ (7*4 ≤ 41 ∧ 7*3 ≤ 51 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 8 = [] := by
    have h : ¬ (8*4 ≤ 41 ∧ 8*3 ≤ 51 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 9 = [] := by
    have h : ¬ (9*4 ≤ 41 ∧ 9*3 ≤ 51 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 10 = [] := by
    have h : ¬ (10*4 ≤ 41 ∧ 10*3 ≤ 51 ∧ 10*slack (4,3) ≤ 3 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*3 ≤ 51 ∧ 11*slack (4,3) ≤ 3 ∧ 11*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 41 51 3 2 = [unpack 21 536877056, unpack 21 4563408656]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 41 51 3 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 41 51 3 2) = [unpack 21 536877056, unpack 21 4563408656]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub169 : enumerate (coreTypes.drop 5) 10 37 49 3 2 = [unpack 19 2162695] := by decide +kernel

theorem sub170 : enumerate (coreTypes.drop 5) 9 33 45 1 2 = [unpack 19 3145734] := by decide +kernel

theorem sub171 : enumerate (coreTypes.drop 4) 10 37 49 3 2 = [unpack 20 34603120, unpack 20 50331745] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 0 = [unpack 20 34603120] := by
    have h : 0*4 ≤ 37 ∧ 0*4 ≤ 49 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 37 49 3 2).map (0::·) = [unpack 20 34603120]
    rw [sub169]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 1 = [unpack 20 50331745] := by
    have h : 1*4 ≤ 37 ∧ 1*4 ≤ 49 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 33 45 1 2).map (1::·) = [unpack 20 50331745]
    rw [sub170]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 2 = [] := by
    have h : ¬ (2*4 ≤ 37 ∧ 2*4 ≤ 49 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 3 = [] := by
    have h : ¬ (3*4 ≤ 37 ∧ 3*4 ≤ 49 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 4 = [] := by
    have h : ¬ (4*4 ≤ 37 ∧ 4*4 ≤ 49 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 5 = [] := by
    have h : ¬ (5*4 ≤ 37 ∧ 5*4 ≤ 49 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 6 = [] := by
    have h : ¬ (6*4 ≤ 37 ∧ 6*4 ≤ 49 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 7 = [] := by
    have h : ¬ (7*4 ≤ 37 ∧ 7*4 ≤ 49 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 8 = [] := by
    have h : ¬ (8*4 ≤ 37 ∧ 8*4 ≤ 49 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 9 = [] := by
    have h : ¬ (9*4 ≤ 37 ∧ 9*4 ≤ 49 ∧ 9*slack (4,4) ≤ 3 ∧ 9*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2 10 = [] := by
    have h : ¬ (10*4 ≤ 37 ∧ 10*4 ≤ 49 ∧ 10*slack (4,4) ≤ 3 ∧ 10*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 10 37 49 3 2 = [unpack 20 34603120, unpack 20 50331745]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 10 37 49 3 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 10 37 49 3 2) = [unpack 20 34603120, unpack 20 50331745]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub172 : enumerate (coreTypes.drop 4) 9 33 46 1 2 = [unpack 20 301989984] := by decide +kernel

theorem sub173 : enumerate (coreTypes.drop 3) 10 37 49 3 2 = [unpack 21 553649920, unpack 21 805307920, unpack 21 4831839745] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 0 = [unpack 21 553649920, unpack 21 805307920] := by
    have h : 0*4 ≤ 37 ∧ 0*3 ≤ 49 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 49 3 2).map (0::·) = [unpack 21 553649920, unpack 21 805307920]
    rw [sub171]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 1 = [unpack 21 4831839745] := by
    have h : 1*4 ≤ 37 ∧ 1*3 ≤ 49 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 33 46 1 2).map (1::·) = [unpack 21 4831839745]
    rw [sub172]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 2 = [] := by
    have h : ¬ (2*4 ≤ 37 ∧ 2*3 ≤ 49 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 3 = [] := by
    have h : ¬ (3*4 ≤ 37 ∧ 3*3 ≤ 49 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 4 = [] := by
    have h : ¬ (4*4 ≤ 37 ∧ 4*3 ≤ 49 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 5 = [] := by
    have h : ¬ (5*4 ≤ 37 ∧ 5*3 ≤ 49 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 6 = [] := by
    have h : ¬ (6*4 ≤ 37 ∧ 6*3 ≤ 49 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 7 = [] := by
    have h : ¬ (7*4 ≤ 37 ∧ 7*3 ≤ 49 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 8 = [] := by
    have h : ¬ (8*4 ≤ 37 ∧ 8*3 ≤ 49 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 9 = [] := by
    have h : ¬ (9*4 ≤ 37 ∧ 9*3 ≤ 49 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2 10 = [] := by
    have h : ¬ (10*4 ≤ 37 ∧ 10*3 ≤ 49 ∧ 10*slack (4,3) ≤ 3 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 37 49 3 2 = [unpack 21 553649920, unpack 21 805307920, unpack 21 4831839745]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 37 49 3 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 37 49 3 2) = [unpack 21 553649920, unpack 21 805307920, unpack 21 4831839745]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub174 : enumerate (coreTypes.drop 3) 9 33 47 3 2 = [unpack 21 8858371584] := by decide +kernel

theorem sub175 : enumerate (coreTypes.drop 3) 8 29 45 3 2 = [] := by decide +kernel

theorem sub176 : enumerate (coreTypes.drop 3) 7 25 43 3 2 = [] := by decide +kernel

theorem sub177 : enumerate (coreTypes.drop 3) 6 21 41 3 2 = [] := by decide +kernel

theorem sub178 : enumerate (coreTypes.drop 3) 5 17 39 3 2 = [] := by decide +kernel

theorem sub179 : enumerate (coreTypes.drop 3) 4 13 37 3 2 = [] := by decide +kernel

theorem sub180 : enumerate (coreTypes.drop 3) 3 9 35 3 2 = [] := by decide +kernel

theorem sub181 : enumerate (coreTypes.drop 3) 2 5 33 3 2 = [] := by decide +kernel

theorem sub182 : enumerate (coreTypes.drop 3) 1 1 31 3 2 = [] := by decide +kernel

theorem sub183 : enumerate (coreTypes.drop 2) 11 41 51 3 2 = [unpack 22 8590032896, unpack 22 73014538496, unpack 22 8858398721, unpack 22 12884926721, unpack 22 77309435921, unpack 22 141733945346] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 0 = [unpack 22 8590032896, unpack 22 73014538496] := by
    have h : 0*4 ≤ 41 ∧ 0*2 ≤ 51 ∧ 0*slack (4,2) ≤ 3 ∧ 0*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 41 51 3 2).map (0::·) = [unpack 22 8590032896, unpack 22 73014538496]
    rw [sub168]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 1 = [unpack 22 8858398721, unpack 22 12884926721, unpack 22 77309435921] := by
    have h : 1*4 ≤ 41 ∧ 1*2 ≤ 51 ∧ 1*slack (4,2) ≤ 3 ∧ 1*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 37 49 3 2).map (1::·) = [unpack 22 8858398721, unpack 22 12884926721, unpack 22 77309435921]
    rw [sub173]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 2 = [unpack 22 141733945346] := by
    have h : 2*4 ≤ 41 ∧ 2*2 ≤ 51 ∧ 2*slack (4,2) ≤ 3 ∧ 2*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 33 47 3 2).map (2::·) = [unpack 22 141733945346]
    rw [sub174]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 3 = [] := by
    have h : 3*4 ≤ 41 ∧ 3*2 ≤ 51 ∧ 3*slack (4,2) ≤ 3 ∧ 3*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 29 45 3 2).map (3::·) = []
    rw [sub175]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 4 = [] := by
    have h : 4*4 ≤ 41 ∧ 4*2 ≤ 51 ∧ 4*slack (4,2) ≤ 3 ∧ 4*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 25 43 3 2).map (4::·) = []
    rw [sub176]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 5 = [] := by
    have h : 5*4 ≤ 41 ∧ 5*2 ≤ 51 ∧ 5*slack (4,2) ≤ 3 ∧ 5*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 21 41 3 2).map (5::·) = []
    rw [sub177]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 6 = [] := by
    have h : 6*4 ≤ 41 ∧ 6*2 ≤ 51 ∧ 6*slack (4,2) ≤ 3 ∧ 6*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 17 39 3 2).map (6::·) = []
    rw [sub178]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 7 = [] := by
    have h : 7*4 ≤ 41 ∧ 7*2 ≤ 51 ∧ 7*slack (4,2) ≤ 3 ∧ 7*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 13 37 3 2).map (7::·) = []
    rw [sub179]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 8 = [] := by
    have h : 8*4 ≤ 41 ∧ 8*2 ≤ 51 ∧ 8*slack (4,2) ≤ 3 ∧ 8*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 9 35 3 2).map (8::·) = []
    rw [sub180]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 9 = [] := by
    have h : 9*4 ≤ 41 ∧ 9*2 ≤ 51 ∧ 9*slack (4,2) ≤ 3 ∧ 9*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 5 33 3 2).map (9::·) = []
    rw [sub181]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 10 = [] := by
    have h : 10*4 ≤ 41 ∧ 10*2 ≤ 51 ∧ 10*slack (4,2) ≤ 3 ∧ 10*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 1 31 3 2).map (10::·) = []
    rw [sub182]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*2 ≤ 51 ∧ 11*slack (4,2) ≤ 3 ∧ 11*five (4,2) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 11 41 51 3 2 = [unpack 22 8590032896, unpack 22 73014538496, unpack 22 8858398721, unpack 22 12884926721, unpack 22 77309435921, unpack 22 141733945346]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 11 41 51 3 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 11 41 51 3 2) = [unpack 22 8590032896, unpack 22 73014538496, unpack 22 8858398721, unpack 22 12884926721, unpack 22 77309435921, unpack 22 141733945346]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub184 : enumerate (coreTypes.drop 5) 10 36 47 2 1 = [unpack 19 18874390] := by decide +kernel

theorem sub185 : enumerate (coreTypes.drop 5) 9 32 43 0 1 = [] := by decide +kernel

theorem sub186 : enumerate (coreTypes.drop 4) 10 36 47 2 1 = [unpack 20 301990240] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 0 = [unpack 20 301990240] := by
    have h : 0*4 ≤ 36 ∧ 0*4 ≤ 47 ∧ 0*slack (4,4) ≤ 2 ∧ 0*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 36 47 2 1).map (0::·) = [unpack 20 301990240]
    rw [sub184]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*4 ≤ 47 ∧ 1*slack (4,4) ≤ 2 ∧ 1*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 32 43 0 1).map (1::·) = []
    rw [sub185]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 2 = [] := by
    have h : ¬ (2*4 ≤ 36 ∧ 2*4 ≤ 47 ∧ 2*slack (4,4) ≤ 2 ∧ 2*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*4 ≤ 47 ∧ 3*slack (4,4) ≤ 2 ∧ 3*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*4 ≤ 47 ∧ 4*slack (4,4) ≤ 2 ∧ 4*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*4 ≤ 47 ∧ 5*slack (4,4) ≤ 2 ∧ 5*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*4 ≤ 47 ∧ 6*slack (4,4) ≤ 2 ∧ 6*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*4 ≤ 47 ∧ 7*slack (4,4) ≤ 2 ∧ 7*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*4 ≤ 47 ∧ 8*slack (4,4) ≤ 2 ∧ 8*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*4 ≤ 47 ∧ 9*slack (4,4) ≤ 2 ∧ 9*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*4 ≤ 47 ∧ 10*slack (4,4) ≤ 2 ∧ 10*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 10 36 47 2 1 = [unpack 20 301990240]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 10 36 47 2 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 10 36 47 2 1) = [unpack 20 301990240]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub187 : enumerate (coreTypes.drop 4) 9 32 44 0 1 = [] := by decide +kernel


end N5Reduction.Core28Histograms.Enum61
