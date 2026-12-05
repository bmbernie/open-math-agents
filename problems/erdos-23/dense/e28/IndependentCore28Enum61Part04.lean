import IndependentCore28Enum61Part03
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub245 : enumerate (coreTypes.drop 5) 10 36 48 3 1 = [unpack 19 34603030] := by
  have row0 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 0 = [] := by
    have h : 0*4 ≤ 36 ∧ 0*5 ≤ 48 ∧ 0*slack (4,5) ≤ 3 ∧ 0*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 10 36 48 3 1).map (0::·) = []
    rw [sub235]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*5 ≤ 48 ∧ 1*slack (4,5) ≤ 3 ∧ 1*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 9 32 43 3 1).map (1::·) = []
    rw [sub236]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*5 ≤ 48 ∧ 2*slack (4,5) ≤ 3 ∧ 2*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 8 28 38 3 1).map (2::·) = []
    rw [sub237]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*5 ≤ 48 ∧ 3*slack (4,5) ≤ 3 ∧ 3*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 7 24 33 3 1).map (3::·) = []
    rw [sub238]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*5 ≤ 48 ∧ 4*slack (4,5) ≤ 3 ∧ 4*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 6 20 28 3 1).map (4::·) = []
    rw [sub239]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*5 ≤ 48 ∧ 5*slack (4,5) ≤ 3 ∧ 5*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 5 16 23 3 1).map (5::·) = []
    rw [sub240]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 6 = [unpack 19 34603030] := by
    have h : 6*4 ≤ 36 ∧ 6*5 ≤ 48 ∧ 6*slack (4,5) ≤ 3 ∧ 6*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 4 12 18 3 1).map (6::·) = [unpack 19 34603030]
    rw [sub241]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*5 ≤ 48 ∧ 7*slack (4,5) ≤ 3 ∧ 7*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 3 8 13 3 1).map (7::·) = []
    rw [sub242]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*5 ≤ 48 ∧ 8*slack (4,5) ≤ 3 ∧ 8*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 2 4 8 3 1).map (8::·) = []
    rw [sub243]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*5 ≤ 48 ∧ 9*slack (4,5) ≤ 3 ∧ 9*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 1 0 3 3 1).map (9::·) = []
    rw [sub244]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*5 ≤ 48 ∧ 10*slack (4,5) ≤ 3 ∧ 10*five (4,5) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,5)::coreTypes.drop 6) 10 36 48 3 1 = [unpack 19 34603030]
  rw [enumerate_step (4,5) (coreTypes.drop 6) 10 36 48 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,5) (coreTypes.drop 6) 10 36 48 3 1) = [unpack 19 34603030]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub246 : enumerate (coreTypes.drop 5) 9 32 44 1 1 = [] := by decide +kernel

theorem sub247 : enumerate (coreTypes.drop 4) 10 36 48 3 1 = [unpack 20 553648480] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 0 = [unpack 20 553648480] := by
    have h : 0*4 ≤ 36 ∧ 0*4 ≤ 48 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 36 48 3 1).map (0::·) = [unpack 20 553648480]
    rw [sub245]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*4 ≤ 48 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 32 44 1 1).map (1::·) = []
    rw [sub246]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 2 = [] := by
    have h : ¬ (2*4 ≤ 36 ∧ 2*4 ≤ 48 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*4 ≤ 48 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*4 ≤ 48 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*4 ≤ 48 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*4 ≤ 48 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*4 ≤ 48 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*4 ≤ 48 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*4 ≤ 48 ∧ 9*slack (4,4) ≤ 3 ∧ 9*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*4 ≤ 48 ∧ 10*slack (4,4) ≤ 3 ∧ 10*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 10 36 48 3 1 = [unpack 20 553648480]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 10 36 48 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 10 36 48 3 1) = [unpack 20 553648480]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub248 : enumerate (coreTypes.drop 4) 9 32 45 1 1 = [unpack 20 67108944] := by decide +kernel

theorem sub249 : enumerate (coreTypes.drop 3) 10 36 48 3 1 = [unpack 21 8858375680, unpack 21 1073743105] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 0 = [unpack 21 8858375680] := by
    have h : 0*4 ≤ 36 ∧ 0*3 ≤ 48 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 36 48 3 1).map (0::·) = [unpack 21 8858375680]
    rw [sub247]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 1 = [unpack 21 1073743105] := by
    have h : 1*4 ≤ 36 ∧ 1*3 ≤ 48 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 45 1 1).map (1::·) = [unpack 21 1073743105]
    rw [sub248]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 2 = [] := by
    have h : ¬ (2*4 ≤ 36 ∧ 2*3 ≤ 48 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*3 ≤ 48 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*3 ≤ 48 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*3 ≤ 48 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*3 ≤ 48 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*3 ≤ 48 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*3 ≤ 48 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*3 ≤ 48 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*3 ≤ 48 ∧ 10*slack (4,3) ≤ 3 ∧ 10*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 36 48 3 1 = [unpack 21 8858375680, unpack 21 1073743105]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 36 48 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 36 48 3 1) = [unpack 21 8858375680, unpack 21 1073743105]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub250 : enumerate (coreTypes.drop 5) 9 32 46 3 1 = [unpack 19 19922949] := by decide +kernel

theorem sub251 : enumerate (coreTypes.drop 5) 8 28 42 1 1 = [] := by decide +kernel

theorem sub252 : enumerate (coreTypes.drop 4) 9 32 46 3 1 = [unpack 20 318767184] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 0 = [unpack 20 318767184] := by
    have h : 0*4 ≤ 32 ∧ 0*4 ≤ 46 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 32 46 3 1).map (0::·) = [unpack 20 318767184]
    rw [sub250]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 1 = [] := by
    have h : 1*4 ≤ 32 ∧ 1*4 ≤ 46 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 28 42 1 1).map (1::·) = []
    rw [sub251]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 2 = [] := by
    have h : ¬ (2*4 ≤ 32 ∧ 2*4 ≤ 46 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 3 = [] := by
    have h : ¬ (3*4 ≤ 32 ∧ 3*4 ≤ 46 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 4 = [] := by
    have h : ¬ (4*4 ≤ 32 ∧ 4*4 ≤ 46 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 5 = [] := by
    have h : ¬ (5*4 ≤ 32 ∧ 5*4 ≤ 46 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 6 = [] := by
    have h : ¬ (6*4 ≤ 32 ∧ 6*4 ≤ 46 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 7 = [] := by
    have h : ¬ (7*4 ≤ 32 ∧ 7*4 ≤ 46 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 8 = [] := by
    have h : ¬ (8*4 ≤ 32 ∧ 8*4 ≤ 46 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1 9 = [] := by
    have h : ¬ (9*4 ≤ 32 ∧ 9*4 ≤ 46 ∧ 9*slack (4,4) ≤ 3 ∧ 9*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 9 32 46 3 1 = [unpack 20 318767184]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 9 32 46 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 9 32 46 3 1) = [unpack 20 318767184]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub253 : enumerate (coreTypes.drop 4) 8 28 43 1 1 = [] := by decide +kernel

theorem sub254 : enumerate (coreTypes.drop 3) 9 32 46 3 1 = [unpack 21 5100274944] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 0 = [unpack 21 5100274944] := by
    have h : 0*4 ≤ 32 ∧ 0*3 ≤ 46 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 46 3 1).map (0::·) = [unpack 21 5100274944]
    rw [sub252]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 1 = [] := by
    have h : 1*4 ≤ 32 ∧ 1*3 ≤ 46 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 28 43 1 1).map (1::·) = []
    rw [sub253]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 2 = [] := by
    have h : ¬ (2*4 ≤ 32 ∧ 2*3 ≤ 46 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 3 = [] := by
    have h : ¬ (3*4 ≤ 32 ∧ 3*3 ≤ 46 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 4 = [] := by
    have h : ¬ (4*4 ≤ 32 ∧ 4*3 ≤ 46 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 5 = [] := by
    have h : ¬ (5*4 ≤ 32 ∧ 5*3 ≤ 46 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 6 = [] := by
    have h : ¬ (6*4 ≤ 32 ∧ 6*3 ≤ 46 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 7 = [] := by
    have h : ¬ (7*4 ≤ 32 ∧ 7*3 ≤ 46 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 8 = [] := by
    have h : ¬ (8*4 ≤ 32 ∧ 8*3 ≤ 46 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1 9 = [] := by
    have h : ¬ (9*4 ≤ 32 ∧ 9*3 ≤ 46 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 32 46 3 1 = [unpack 21 5100274944]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 32 46 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 32 46 3 1) = [unpack 21 5100274944]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub255 : enumerate (coreTypes.drop 3) 8 28 44 3 1 = [] := by decide +kernel

theorem sub256 : enumerate (coreTypes.drop 3) 7 24 42 3 1 = [] := by decide +kernel

theorem sub257 : enumerate (coreTypes.drop 3) 6 20 40 3 1 = [] := by decide +kernel

theorem sub258 : enumerate (coreTypes.drop 3) 5 16 38 3 1 = [] := by decide +kernel

theorem sub259 : enumerate (coreTypes.drop 3) 4 12 36 3 1 = [] := by decide +kernel

theorem sub260 : enumerate (coreTypes.drop 3) 3 8 34 3 1 = [] := by decide +kernel

theorem sub261 : enumerate (coreTypes.drop 3) 2 4 32 3 1 = [] := by decide +kernel

theorem sub262 : enumerate (coreTypes.drop 3) 1 0 30 3 1 = [] := by decide +kernel

theorem sub263 : enumerate (coreTypes.drop 2) 10 36 48 3 1 = [unpack 22 141734010880, unpack 22 17179889680, unpack 22 81604399105] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 0 = [unpack 22 141734010880, unpack 22 17179889680] := by
    have h : 0*4 ≤ 36 ∧ 0*2 ≤ 48 ∧ 0*slack (4,2) ≤ 3 ∧ 0*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 36 48 3 1).map (0::·) = [unpack 22 141734010880, unpack 22 17179889680]
    rw [sub249]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 1 = [unpack 22 81604399105] := by
    have h : 1*4 ≤ 36 ∧ 1*2 ≤ 48 ∧ 1*slack (4,2) ≤ 3 ∧ 1*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 32 46 3 1).map (1::·) = [unpack 22 81604399105]
    rw [sub254]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*2 ≤ 48 ∧ 2*slack (4,2) ≤ 3 ∧ 2*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 28 44 3 1).map (2::·) = []
    rw [sub255]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*2 ≤ 48 ∧ 3*slack (4,2) ≤ 3 ∧ 3*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 24 42 3 1).map (3::·) = []
    rw [sub256]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*2 ≤ 48 ∧ 4*slack (4,2) ≤ 3 ∧ 4*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 20 40 3 1).map (4::·) = []
    rw [sub257]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*2 ≤ 48 ∧ 5*slack (4,2) ≤ 3 ∧ 5*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 16 38 3 1).map (5::·) = []
    rw [sub258]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 6 = [] := by
    have h : 6*4 ≤ 36 ∧ 6*2 ≤ 48 ∧ 6*slack (4,2) ≤ 3 ∧ 6*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 12 36 3 1).map (6::·) = []
    rw [sub259]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*2 ≤ 48 ∧ 7*slack (4,2) ≤ 3 ∧ 7*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 8 34 3 1).map (7::·) = []
    rw [sub260]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*2 ≤ 48 ∧ 8*slack (4,2) ≤ 3 ∧ 8*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 4 32 3 1).map (8::·) = []
    rw [sub261]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*2 ≤ 48 ∧ 9*slack (4,2) ≤ 3 ∧ 9*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 0 30 3 1).map (9::·) = []
    rw [sub262]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*2 ≤ 48 ∧ 10*slack (4,2) ≤ 3 ∧ 10*five (4,2) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 10 36 48 3 1 = [unpack 22 141734010880, unpack 22 17179889680, unpack 22 81604399105]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 10 36 48 3 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 10 36 48 3 1) = [unpack 22 141734010880, unpack 22 17179889680, unpack 22 81604399105]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub264 : enumerate (coreTypes.drop 5) 9 31 44 2 0 = [] := by decide +kernel

theorem sub265 : enumerate (coreTypes.drop 5) 8 27 40 0 0 = [unpack 19 5242883] := by decide +kernel

theorem sub266 : enumerate (coreTypes.drop 4) 9 31 44 2 0 = [unpack 20 83886129] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 0 = [] := by
    have h : 0*4 ≤ 31 ∧ 0*4 ≤ 44 ∧ 0*slack (4,4) ≤ 2 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 31 44 2 0).map (0::·) = []
    rw [sub264]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 1 = [unpack 20 83886129] := by
    have h : 1*4 ≤ 31 ∧ 1*4 ≤ 44 ∧ 1*slack (4,4) ≤ 2 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 40 0 0).map (1::·) = [unpack 20 83886129]
    rw [sub265]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 2 = [] := by
    have h : ¬ (2*4 ≤ 31 ∧ 2*4 ≤ 44 ∧ 2*slack (4,4) ≤ 2 ∧ 2*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*4 ≤ 44 ∧ 3*slack (4,4) ≤ 2 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*4 ≤ 44 ∧ 4*slack (4,4) ≤ 2 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*4 ≤ 44 ∧ 5*slack (4,4) ≤ 2 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*4 ≤ 44 ∧ 6*slack (4,4) ≤ 2 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*4 ≤ 44 ∧ 7*slack (4,4) ≤ 2 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*4 ≤ 44 ∧ 8*slack (4,4) ≤ 2 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*4 ≤ 44 ∧ 9*slack (4,4) ≤ 2 ∧ 9*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 9 31 44 2 0 = [unpack 20 83886129]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 9 31 44 2 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 9 31 44 2 0) = [unpack 20 83886129]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub267 : enumerate (coreTypes.drop 4) 8 27 41 0 0 = [] := by decide +kernel

theorem sub268 : enumerate (coreTypes.drop 3) 9 31 44 2 0 = [unpack 21 1342178064] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 0 = [unpack 21 1342178064] := by
    have h : 0*4 ≤ 31 ∧ 0*3 ≤ 44 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 31 44 2 0).map (0::·) = [unpack 21 1342178064]
    rw [sub266]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 1 = [] := by
    have h : 1*4 ≤ 31 ∧ 1*3 ≤ 44 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 41 0 0).map (1::·) = []
    rw [sub267]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 2 = [] := by
    have h : ¬ (2*4 ≤ 31 ∧ 2*3 ≤ 44 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*3 ≤ 44 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*3 ≤ 44 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*3 ≤ 44 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*3 ≤ 44 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*3 ≤ 44 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*3 ≤ 44 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*3 ≤ 44 ∧ 9*slack (4,3) ≤ 2 ∧ 9*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 31 44 2 0 = [unpack 21 1342178064]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 31 44 2 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 31 44 2 0) = [unpack 21 1342178064]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub269 : enumerate (coreTypes.drop 5) 8 27 42 2 0 = [unpack 19 36700163] := by decide +kernel

theorem sub270 : enumerate (coreTypes.drop 5) 7 23 38 0 0 = [] := by decide +kernel

theorem sub271 : enumerate (coreTypes.drop 4) 8 27 42 2 0 = [unpack 20 587202608] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 0 = [unpack 20 587202608] := by
    have h : 0*4 ≤ 27 ∧ 0*4 ≤ 42 ∧ 0*slack (4,4) ≤ 2 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 42 2 0).map (0::·) = [unpack 20 587202608]
    rw [sub269]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*4 ≤ 42 ∧ 1*slack (4,4) ≤ 2 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 7 23 38 0 0).map (1::·) = []
    rw [sub270]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 2 = [] := by
    have h : ¬ (2*4 ≤ 27 ∧ 2*4 ≤ 42 ∧ 2*slack (4,4) ≤ 2 ∧ 2*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*4 ≤ 42 ∧ 3*slack (4,4) ≤ 2 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*4 ≤ 42 ∧ 4*slack (4,4) ≤ 2 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*4 ≤ 42 ∧ 5*slack (4,4) ≤ 2 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*4 ≤ 42 ∧ 6*slack (4,4) ≤ 2 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*4 ≤ 42 ∧ 7*slack (4,4) ≤ 2 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*4 ≤ 42 ∧ 8*slack (4,4) ≤ 2 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 8 27 42 2 0 = [unpack 20 587202608]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 8 27 42 2 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 8 27 42 2 0) = [unpack 20 587202608]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub272 : enumerate (coreTypes.drop 4) 7 23 39 0 0 = [] := by decide +kernel

theorem sub273 : enumerate (coreTypes.drop 3) 8 27 42 2 0 = [unpack 21 9395241728] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 0 = [unpack 21 9395241728] := by
    have h : 0*4 ≤ 27 ∧ 0*3 ≤ 42 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 42 2 0).map (0::·) = [unpack 21 9395241728]
    rw [sub271]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*3 ≤ 42 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 7 23 39 0 0).map (1::·) = []
    rw [sub272]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 2 = [] := by
    have h : ¬ (2*4 ≤ 27 ∧ 2*3 ≤ 42 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*3 ≤ 42 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*3 ≤ 42 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*3 ≤ 42 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*3 ≤ 42 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*3 ≤ 42 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*3 ≤ 42 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 8 27 42 2 0 = [unpack 21 9395241728]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 8 27 42 2 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 8 27 42 2 0) = [unpack 21 9395241728]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub274 : enumerate (coreTypes.drop 3) 7 23 40 2 0 = [] := by decide +kernel

theorem sub275 : enumerate (coreTypes.drop 3) 6 19 38 2 0 = [] := by decide +kernel

theorem sub276 : enumerate (coreTypes.drop 3) 5 15 36 2 0 = [] := by decide +kernel

theorem sub277 : enumerate (coreTypes.drop 3) 4 11 34 2 0 = [] := by decide +kernel

theorem sub278 : enumerate (coreTypes.drop 3) 3 7 32 2 0 = [] := by decide +kernel

theorem sub279 : enumerate (coreTypes.drop 3) 2 3 30 2 0 = [] := by decide +kernel

theorem sub280 : enumerate (coreTypes.drop 2) 9 31 44 2 0 = [unpack 22 21474849024, unpack 22 150323867649] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 0 = [unpack 22 21474849024] := by
    have h : 0*4 ≤ 31 ∧ 0*2 ≤ 44 ∧ 0*slack (4,2) ≤ 2 ∧ 0*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 31 44 2 0).map (0::·) = [unpack 22 21474849024]
    rw [sub268]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 1 = [unpack 22 150323867649] := by
    have h : 1*4 ≤ 31 ∧ 1*2 ≤ 44 ∧ 1*slack (4,2) ≤ 2 ∧ 1*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 27 42 2 0).map (1::·) = [unpack 22 150323867649]
    rw [sub273]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*2 ≤ 44 ∧ 2*slack (4,2) ≤ 2 ∧ 2*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 23 40 2 0).map (2::·) = []
    rw [sub274]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*2 ≤ 44 ∧ 3*slack (4,2) ≤ 2 ∧ 3*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 19 38 2 0).map (3::·) = []
    rw [sub275]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 4 = [] := by
    have h : 4*4 ≤ 31 ∧ 4*2 ≤ 44 ∧ 4*slack (4,2) ≤ 2 ∧ 4*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 15 36 2 0).map (4::·) = []
    rw [sub276]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*2 ≤ 44 ∧ 5*slack (4,2) ≤ 2 ∧ 5*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 11 34 2 0).map (5::·) = []
    rw [sub277]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*2 ≤ 44 ∧ 6*slack (4,2) ≤ 2 ∧ 6*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 7 32 2 0).map (6::·) = []
    rw [sub278]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*2 ≤ 44 ∧ 7*slack (4,2) ≤ 2 ∧ 7*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 3 30 2 0).map (7::·) = []
    rw [sub279]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*2 ≤ 44 ∧ 8*slack (4,2) ≤ 2 ∧ 8*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*2 ≤ 44 ∧ 9*slack (4,2) ≤ 2 ∧ 9*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 9 31 44 2 0 = [unpack 22 21474849024, unpack 22 150323867649]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 9 31 44 2 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 9 31 44 2 0) = [unpack 22 21474849024, unpack 22 150323867649]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub281 : enumerate (coreTypes.drop 1) 11 41 52 4 2 = [unpack 23 137456254976, unpack 23 1168232677376, unpack 23 2199024766976, unpack 23 206158827776, unpack 23 206158888976, unpack 23 1172526530576, unpack 23 1236950978576, unpack 23 2267743125776, unpack 23 3298535276576, unpack 23 2267744174081, unpack 23 274878234881, unpack 23 1305670385681, unpack 23 343597584386, unpack 23 2405181882386] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 0 = [unpack 23 137456254976, unpack 23 1168232677376, unpack 23 2199024766976, unpack 23 206158827776, unpack 23 206158888976, unpack 23 1172526530576, unpack 23 1236950978576, unpack 23 2267743125776, unpack 23 3298535276576] := by
    have h : 0*5 ≤ 41 ∧ 0*4 ≤ 52 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 11 41 52 4 2).map (0::·) = [unpack 23 137456254976, unpack 23 1168232677376, unpack 23 2199024766976, unpack 23 206158827776, unpack 23 206158888976, unpack 23 1172526530576, unpack 23 1236950978576, unpack 23 2267743125776, unpack 23 3298535276576]
    rw [sub234]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 1 = [unpack 23 2267744174081, unpack 23 274878234881, unpack 23 1305670385681] := by
    have h : 1*5 ≤ 41 ∧ 1*4 ≤ 52 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 10 36 48 3 1).map (1::·) = [unpack 23 2267744174081, unpack 23 274878234881, unpack 23 1305670385681]
    rw [sub263]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 2 = [unpack 23 343597584386, unpack 23 2405181882386] := by
    have h : 2*5 ≤ 41 ∧ 2*4 ≤ 52 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 9 31 44 2 0).map (2::·) = [unpack 23 343597584386, unpack 23 2405181882386]
    rw [sub280]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 3 = [] := by
    have h : ¬ (3*5 ≤ 41 ∧ 3*4 ≤ 52 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 4 = [] := by
    have h : ¬ (4*5 ≤ 41 ∧ 4*4 ≤ 52 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 5 = [] := by
    have h : ¬ (5*5 ≤ 41 ∧ 5*4 ≤ 52 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 6 = [] := by
    have h : ¬ (6*5 ≤ 41 ∧ 6*4 ≤ 52 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 7 = [] := by
    have h : ¬ (7*5 ≤ 41 ∧ 7*4 ≤ 52 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 8 = [] := by
    have h : ¬ (8*5 ≤ 41 ∧ 8*4 ≤ 52 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 9 = [] := by
    have h : ¬ (9*5 ≤ 41 ∧ 9*4 ≤ 52 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 10 = [] := by
    have h : ¬ (10*5 ≤ 41 ∧ 10*4 ≤ 52 ∧ 10*slack (5,4) ≤ 4 ∧ 10*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2 11 = [] := by
    have h : ¬ (11*5 ≤ 41 ∧ 11*4 ≤ 52 ∧ 11*slack (5,4) ≤ 4 ∧ 11*five (5,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 11 41 52 4 2 = [unpack 23 137456254976, unpack 23 1168232677376, unpack 23 2199024766976, unpack 23 206158827776, unpack 23 206158888976, unpack 23 1172526530576, unpack 23 1236950978576, unpack 23 2267743125776, unpack 23 3298535276576, unpack 23 2267744174081, unpack 23 274878234881, unpack 23 1305670385681, unpack 23 343597584386, unpack 23 2405181882386]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 11 41 52 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 11 41 52 4 2) = [unpack 23 137456254976, unpack 23 1168232677376, unpack 23 2199024766976, unpack 23 206158827776, unpack 23 206158888976, unpack 23 1172526530576, unpack 23 1236950978576, unpack 23 2267743125776, unpack 23 3298535276576, unpack 23 2267744174081, unpack 23 274878234881, unpack 23 1305670385681, unpack 23 343597584386, unpack 23 2405181882386]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub282 : enumerate (coreTypes.drop 6) 10 36 49 4 1 = [] := by decide +kernel

theorem sub283 : enumerate (coreTypes.drop 6) 9 32 44 4 1 = [] := by decide +kernel

theorem sub284 : enumerate (coreTypes.drop 6) 8 28 39 4 1 = [] := by decide +kernel

theorem sub285 : enumerate (coreTypes.drop 6) 7 24 34 4 1 = [] := by decide +kernel

theorem sub286 : enumerate (coreTypes.drop 6) 6 20 29 4 1 = [] := by decide +kernel

theorem sub287 : enumerate (coreTypes.drop 6) 5 16 24 4 1 = [] := by decide +kernel

theorem sub288 : enumerate (coreTypes.drop 6) 4 12 19 4 1 = [unpack 18 200704, unpack 18 3145729] := by decide +kernel

theorem sub289 : enumerate (coreTypes.drop 6) 3 8 14 4 1 = [unpack 18 4295098368] := by decide +kernel

theorem sub290 : enumerate (coreTypes.drop 6) 2 4 9 4 1 = [] := by decide +kernel

theorem sub291 : enumerate (coreTypes.drop 6) 1 0 4 4 1 = [] := by decide +kernel


end N5Reduction.Core28Histograms.Enum61
