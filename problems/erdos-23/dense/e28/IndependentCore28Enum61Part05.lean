import IndependentCore28Enum61Part04
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub292 : enumerate (coreTypes.drop 5) 10 36 49 4 1 = [unpack 19 3211270, unpack 19 50331670, unpack 19 68721573895] := by
  have row0 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 0 = [] := by
    have h : 0*4 ≤ 36 ∧ 0*5 ≤ 49 ∧ 0*slack (4,5) ≤ 4 ∧ 0*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 10 36 49 4 1).map (0::·) = []
    rw [sub282]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*5 ≤ 49 ∧ 1*slack (4,5) ≤ 4 ∧ 1*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 9 32 44 4 1).map (1::·) = []
    rw [sub283]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*5 ≤ 49 ∧ 2*slack (4,5) ≤ 4 ∧ 2*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 8 28 39 4 1).map (2::·) = []
    rw [sub284]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*5 ≤ 49 ∧ 3*slack (4,5) ≤ 4 ∧ 3*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 7 24 34 4 1).map (3::·) = []
    rw [sub285]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*5 ≤ 49 ∧ 4*slack (4,5) ≤ 4 ∧ 4*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 6 20 29 4 1).map (4::·) = []
    rw [sub286]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*5 ≤ 49 ∧ 5*slack (4,5) ≤ 4 ∧ 5*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 5 16 24 4 1).map (5::·) = []
    rw [sub287]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 6 = [unpack 19 3211270, unpack 19 50331670] := by
    have h : 6*4 ≤ 36 ∧ 6*5 ≤ 49 ∧ 6*slack (4,5) ≤ 4 ∧ 6*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 4 12 19 4 1).map (6::·) = [unpack 19 3211270, unpack 19 50331670]
    rw [sub288]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 7 = [unpack 19 68721573895] := by
    have h : 7*4 ≤ 36 ∧ 7*5 ≤ 49 ∧ 7*slack (4,5) ≤ 4 ∧ 7*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 3 8 14 4 1).map (7::·) = [unpack 19 68721573895]
    rw [sub289]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*5 ≤ 49 ∧ 8*slack (4,5) ≤ 4 ∧ 8*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 2 4 9 4 1).map (8::·) = []
    rw [sub290]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*5 ≤ 49 ∧ 9*slack (4,5) ≤ 4 ∧ 9*five (4,5) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 1 0 4 4 1).map (9::·) = []
    rw [sub291]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*5 ≤ 49 ∧ 10*slack (4,5) ≤ 4 ∧ 10*five (4,5) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,5)::coreTypes.drop 6) 10 36 49 4 1 = [unpack 19 3211270, unpack 19 50331670, unpack 19 68721573895]
  rw [enumerate_step (4,5) (coreTypes.drop 6) 10 36 49 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,5) (coreTypes.drop 6) 10 36 49 4 1) = [unpack 19 3211270, unpack 19 50331670, unpack 19 68721573895]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub293 : enumerate (coreTypes.drop 5) 9 32 45 2 1 = [unpack 19 4194309] := by decide +kernel

theorem sub294 : enumerate (coreTypes.drop 5) 8 28 41 0 1 = [] := by decide +kernel

theorem sub295 : enumerate (coreTypes.drop 4) 10 36 49 4 1 = [unpack 20 51380320, unpack 20 805306720, unpack 20 1099545182320, unpack 20 67108945] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 0 = [unpack 20 51380320, unpack 20 805306720, unpack 20 1099545182320] := by
    have h : 0*4 ≤ 36 ∧ 0*4 ≤ 49 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 36 49 4 1).map (0::·) = [unpack 20 51380320, unpack 20 805306720, unpack 20 1099545182320]
    rw [sub292]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 1 = [unpack 20 67108945] := by
    have h : 1*4 ≤ 36 ∧ 1*4 ≤ 49 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 32 45 2 1).map (1::·) = [unpack 20 67108945]
    rw [sub293]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*4 ≤ 49 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 28 41 0 1).map (2::·) = []
    rw [sub294]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*4 ≤ 49 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*4 ≤ 49 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*4 ≤ 49 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*4 ≤ 49 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*4 ≤ 49 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*4 ≤ 49 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*4 ≤ 49 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*4 ≤ 49 ∧ 10*slack (4,4) ≤ 4 ∧ 10*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 10 36 49 4 1 = [unpack 20 51380320, unpack 20 805306720, unpack 20 1099545182320, unpack 20 67108945]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 10 36 49 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 10 36 49 4 1) = [unpack 20 51380320, unpack 20 805306720, unpack 20 1099545182320, unpack 20 67108945]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub296 : enumerate (coreTypes.drop 4) 9 32 46 2 1 = [unpack 20 318767184] := by decide +kernel

theorem sub297 : enumerate (coreTypes.drop 4) 8 28 43 0 1 = [] := by decide +kernel

theorem sub298 : enumerate (coreTypes.drop 3) 10 36 49 4 1 = [unpack 21 822085120, unpack 21 12884907520, unpack 21 17592722917120, unpack 21 1073743120, unpack 21 5100274945] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 0 = [unpack 21 822085120, unpack 21 12884907520, unpack 21 17592722917120, unpack 21 1073743120] := by
    have h : 0*4 ≤ 36 ∧ 0*3 ≤ 49 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 36 49 4 1).map (0::·) = [unpack 21 822085120, unpack 21 12884907520, unpack 21 17592722917120, unpack 21 1073743120]
    rw [sub295]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 1 = [unpack 21 5100274945] := by
    have h : 1*4 ≤ 36 ∧ 1*3 ≤ 49 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 46 2 1).map (1::·) = [unpack 21 5100274945]
    rw [sub296]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*3 ≤ 49 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 28 43 0 1).map (2::·) = []
    rw [sub297]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*3 ≤ 49 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*3 ≤ 49 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*3 ≤ 49 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*3 ≤ 49 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*3 ≤ 49 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*3 ≤ 49 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*3 ≤ 49 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*3 ≤ 49 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 36 49 4 1 = [unpack 21 822085120, unpack 21 12884907520, unpack 21 17592722917120, unpack 21 1073743120, unpack 21 5100274945]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 36 49 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 36 49 4 1) = [unpack 21 822085120, unpack 21 12884907520, unpack 21 17592722917120, unpack 21 1073743120, unpack 21 5100274945]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub299 : enumerate (coreTypes.drop 5) 9 32 47 4 1 = [unpack 19 35651589] := by decide +kernel

theorem sub300 : enumerate (coreTypes.drop 5) 8 28 43 2 1 = [] := by decide +kernel

theorem sub301 : enumerate (coreTypes.drop 5) 7 24 39 0 1 = [] := by decide +kernel

theorem sub302 : enumerate (coreTypes.drop 4) 9 32 47 4 1 = [unpack 20 570425424] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 0 = [unpack 20 570425424] := by
    have h : 0*4 ≤ 32 ∧ 0*4 ≤ 47 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 32 47 4 1).map (0::·) = [unpack 20 570425424]
    rw [sub299]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 1 = [] := by
    have h : 1*4 ≤ 32 ∧ 1*4 ≤ 47 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 28 43 2 1).map (1::·) = []
    rw [sub300]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 2 = [] := by
    have h : 2*4 ≤ 32 ∧ 2*4 ≤ 47 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 7 24 39 0 1).map (2::·) = []
    rw [sub301]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 3 = [] := by
    have h : ¬ (3*4 ≤ 32 ∧ 3*4 ≤ 47 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 4 = [] := by
    have h : ¬ (4*4 ≤ 32 ∧ 4*4 ≤ 47 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 5 = [] := by
    have h : ¬ (5*4 ≤ 32 ∧ 5*4 ≤ 47 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 6 = [] := by
    have h : ¬ (6*4 ≤ 32 ∧ 6*4 ≤ 47 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 7 = [] := by
    have h : ¬ (7*4 ≤ 32 ∧ 7*4 ≤ 47 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 8 = [] := by
    have h : ¬ (8*4 ≤ 32 ∧ 8*4 ≤ 47 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1 9 = [] := by
    have h : ¬ (9*4 ≤ 32 ∧ 9*4 ≤ 47 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 9 32 47 4 1 = [unpack 20 570425424]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 9 32 47 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 9 32 47 4 1) = [unpack 20 570425424]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub303 : enumerate (coreTypes.drop 4) 8 28 44 2 1 = [] := by decide +kernel

theorem sub304 : enumerate (coreTypes.drop 4) 7 24 41 0 1 = [] := by decide +kernel

theorem sub305 : enumerate (coreTypes.drop 3) 9 32 47 4 1 = [unpack 21 9126806784] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 0 = [unpack 21 9126806784] := by
    have h : 0*4 ≤ 32 ∧ 0*3 ≤ 47 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 47 4 1).map (0::·) = [unpack 21 9126806784]
    rw [sub302]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 1 = [] := by
    have h : 1*4 ≤ 32 ∧ 1*3 ≤ 47 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 28 44 2 1).map (1::·) = []
    rw [sub303]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 2 = [] := by
    have h : 2*4 ≤ 32 ∧ 2*3 ≤ 47 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 7 24 41 0 1).map (2::·) = []
    rw [sub304]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 3 = [] := by
    have h : ¬ (3*4 ≤ 32 ∧ 3*3 ≤ 47 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 4 = [] := by
    have h : ¬ (4*4 ≤ 32 ∧ 4*3 ≤ 47 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 5 = [] := by
    have h : ¬ (5*4 ≤ 32 ∧ 5*3 ≤ 47 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 6 = [] := by
    have h : ¬ (6*4 ≤ 32 ∧ 6*3 ≤ 47 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 7 = [] := by
    have h : ¬ (7*4 ≤ 32 ∧ 7*3 ≤ 47 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 8 = [] := by
    have h : ¬ (8*4 ≤ 32 ∧ 8*3 ≤ 47 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1 9 = [] := by
    have h : ¬ (9*4 ≤ 32 ∧ 9*3 ≤ 47 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 32 47 4 1 = [unpack 21 9126806784]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 32 47 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 32 47 4 1) = [unpack 21 9126806784]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub306 : enumerate (coreTypes.drop 3) 8 28 45 4 1 = [] := by decide +kernel

theorem sub307 : enumerate (coreTypes.drop 3) 7 24 43 4 1 = [] := by decide +kernel

theorem sub308 : enumerate (coreTypes.drop 3) 6 20 41 4 1 = [] := by decide +kernel

theorem sub309 : enumerate (coreTypes.drop 3) 5 16 39 4 1 = [] := by decide +kernel

theorem sub310 : enumerate (coreTypes.drop 3) 4 12 37 4 1 = [] := by decide +kernel

theorem sub311 : enumerate (coreTypes.drop 3) 3 8 35 4 1 = [] := by decide +kernel

theorem sub312 : enumerate (coreTypes.drop 3) 2 4 33 4 1 = [] := by decide +kernel

theorem sub313 : enumerate (coreTypes.drop 3) 1 0 31 4 1 = [] := by decide +kernel

theorem sub314 : enumerate (coreTypes.drop 2) 10 36 49 4 1 = [unpack 22 13153361920, unpack 22 206158520320, unpack 22 281483566673920, unpack 22 17179889920, unpack 22 81604399120, unpack 22 146028908545] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 0 = [unpack 22 13153361920, unpack 22 206158520320, unpack 22 281483566673920, unpack 22 17179889920, unpack 22 81604399120] := by
    have h : 0*4 ≤ 36 ∧ 0*2 ≤ 49 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 36 49 4 1).map (0::·) = [unpack 22 13153361920, unpack 22 206158520320, unpack 22 281483566673920, unpack 22 17179889920, unpack 22 81604399120]
    rw [sub298]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 1 = [unpack 22 146028908545] := by
    have h : 1*4 ≤ 36 ∧ 1*2 ≤ 49 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 32 47 4 1).map (1::·) = [unpack 22 146028908545]
    rw [sub305]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*2 ≤ 49 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 28 45 4 1).map (2::·) = []
    rw [sub306]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*2 ≤ 49 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 24 43 4 1).map (3::·) = []
    rw [sub307]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*2 ≤ 49 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 20 41 4 1).map (4::·) = []
    rw [sub308]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*2 ≤ 49 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 16 39 4 1).map (5::·) = []
    rw [sub309]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 6 = [] := by
    have h : 6*4 ≤ 36 ∧ 6*2 ≤ 49 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 12 37 4 1).map (6::·) = []
    rw [sub310]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*2 ≤ 49 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 8 35 4 1).map (7::·) = []
    rw [sub311]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*2 ≤ 49 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 4 33 4 1).map (8::·) = []
    rw [sub312]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*2 ≤ 49 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 0 31 4 1).map (9::·) = []
    rw [sub313]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*2 ≤ 49 ∧ 10*slack (4,2) ≤ 4 ∧ 10*five (4,2) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 10 36 49 4 1 = [unpack 22 13153361920, unpack 22 206158520320, unpack 22 281483566673920, unpack 22 17179889920, unpack 22 81604399120, unpack 22 146028908545]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 10 36 49 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 10 36 49 4 1) = [unpack 22 13153361920, unpack 22 206158520320, unpack 22 281483566673920, unpack 22 17179889920, unpack 22 81604399120, unpack 22 146028908545]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub315 : enumerate (coreTypes.drop 6) 9 31 45 3 0 = [] := by decide +kernel

theorem sub316 : enumerate (coreTypes.drop 6) 8 27 40 3 0 = [] := by decide +kernel

theorem sub317 : enumerate (coreTypes.drop 6) 7 23 35 3 0 = [] := by decide +kernel

theorem sub318 : enumerate (coreTypes.drop 6) 6 19 30 3 0 = [] := by decide +kernel

theorem sub319 : enumerate (coreTypes.drop 6) 5 15 25 3 0 = [unpack 18 327680] := by decide +kernel

theorem sub320 : enumerate (coreTypes.drop 6) 4 11 20 3 0 = [] := by decide +kernel

theorem sub321 : enumerate (coreTypes.drop 6) 3 7 15 3 0 = [] := by decide +kernel

theorem sub322 : enumerate (coreTypes.drop 6) 2 3 10 3 0 = [] := by decide +kernel

theorem sub323 : enumerate (coreTypes.drop 5) 9 31 45 3 0 = [unpack 19 5242884] := by
  have row0 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 0 = [] := by
    have h : 0*4 ≤ 31 ∧ 0*5 ≤ 45 ∧ 0*slack (4,5) ≤ 3 ∧ 0*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 9 31 45 3 0).map (0::·) = []
    rw [sub315]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 1 = [] := by
    have h : 1*4 ≤ 31 ∧ 1*5 ≤ 45 ∧ 1*slack (4,5) ≤ 3 ∧ 1*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 8 27 40 3 0).map (1::·) = []
    rw [sub316]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*5 ≤ 45 ∧ 2*slack (4,5) ≤ 3 ∧ 2*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 7 23 35 3 0).map (2::·) = []
    rw [sub317]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*5 ≤ 45 ∧ 3*slack (4,5) ≤ 3 ∧ 3*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 6 19 30 3 0).map (3::·) = []
    rw [sub318]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 4 = [unpack 19 5242884] := by
    have h : 4*4 ≤ 31 ∧ 4*5 ≤ 45 ∧ 4*slack (4,5) ≤ 3 ∧ 4*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 5 15 25 3 0).map (4::·) = [unpack 19 5242884]
    rw [sub319]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*5 ≤ 45 ∧ 5*slack (4,5) ≤ 3 ∧ 5*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 4 11 20 3 0).map (5::·) = []
    rw [sub320]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*5 ≤ 45 ∧ 6*slack (4,5) ≤ 3 ∧ 6*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 3 7 15 3 0).map (6::·) = []
    rw [sub321]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*5 ≤ 45 ∧ 7*slack (4,5) ≤ 3 ∧ 7*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 2 3 10 3 0).map (7::·) = []
    rw [sub322]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*5 ≤ 45 ∧ 8*slack (4,5) ≤ 3 ∧ 8*five (4,5) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*5 ≤ 45 ∧ 9*slack (4,5) ≤ 3 ∧ 9*five (4,5) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,5)::coreTypes.drop 6) 9 31 45 3 0 = [unpack 19 5242884]
  rw [enumerate_step (4,5) (coreTypes.drop 6) 9 31 45 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,5) (coreTypes.drop 6) 9 31 45 3 0) = [unpack 19 5242884]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub324 : enumerate (coreTypes.drop 5) 8 27 41 1 0 = [unpack 19 20971523] := by decide +kernel

theorem sub325 : enumerate (coreTypes.drop 4) 9 31 45 3 0 = [unpack 20 83886144, unpack 20 335544369] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 0 = [unpack 20 83886144] := by
    have h : 0*4 ≤ 31 ∧ 0*4 ≤ 45 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 31 45 3 0).map (0::·) = [unpack 20 83886144]
    rw [sub323]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 1 = [unpack 20 335544369] := by
    have h : 1*4 ≤ 31 ∧ 1*4 ≤ 45 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 41 1 0).map (1::·) = [unpack 20 335544369]
    rw [sub324]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 2 = [] := by
    have h : ¬ (2*4 ≤ 31 ∧ 2*4 ≤ 45 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*4 ≤ 45 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*4 ≤ 45 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*4 ≤ 45 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*4 ≤ 45 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*4 ≤ 45 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*4 ≤ 45 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*4 ≤ 45 ∧ 9*slack (4,4) ≤ 3 ∧ 9*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 9 31 45 3 0 = [unpack 20 83886144, unpack 20 335544369]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 9 31 45 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 9 31 45 3 0) = [unpack 20 83886144, unpack 20 335544369]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub326 : enumerate (coreTypes.drop 4) 8 27 42 1 0 = [] := by decide +kernel

theorem sub327 : enumerate (coreTypes.drop 3) 9 31 45 3 0 = [unpack 21 1342178304, unpack 21 5368709904] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 0 = [unpack 21 1342178304, unpack 21 5368709904] := by
    have h : 0*4 ≤ 31 ∧ 0*3 ≤ 45 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 31 45 3 0).map (0::·) = [unpack 21 1342178304, unpack 21 5368709904]
    rw [sub325]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 1 = [] := by
    have h : 1*4 ≤ 31 ∧ 1*3 ≤ 45 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 42 1 0).map (1::·) = []
    rw [sub326]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 2 = [] := by
    have h : ¬ (2*4 ≤ 31 ∧ 2*3 ≤ 45 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*3 ≤ 45 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*3 ≤ 45 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*3 ≤ 45 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*3 ≤ 45 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*3 ≤ 45 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*3 ≤ 45 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*3 ≤ 45 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 31 45 3 0 = [unpack 21 1342178304, unpack 21 5368709904]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 31 45 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 31 45 3 0) = [unpack 21 1342178304, unpack 21 5368709904]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub328 : enumerate (coreTypes.drop 5) 8 27 43 3 0 = [unpack 19 52428803] := by decide +kernel

theorem sub329 : enumerate (coreTypes.drop 5) 7 23 39 1 0 = [] := by decide +kernel

theorem sub330 : enumerate (coreTypes.drop 4) 8 27 43 3 0 = [unpack 20 838860848] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 0 = [unpack 20 838860848] := by
    have h : 0*4 ≤ 27 ∧ 0*4 ≤ 43 ∧ 0*slack (4,4) ≤ 3 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 43 3 0).map (0::·) = [unpack 20 838860848]
    rw [sub328]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*4 ≤ 43 ∧ 1*slack (4,4) ≤ 3 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 7 23 39 1 0).map (1::·) = []
    rw [sub329]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 2 = [] := by
    have h : ¬ (2*4 ≤ 27 ∧ 2*4 ≤ 43 ∧ 2*slack (4,4) ≤ 3 ∧ 2*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*4 ≤ 43 ∧ 3*slack (4,4) ≤ 3 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*4 ≤ 43 ∧ 4*slack (4,4) ≤ 3 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*4 ≤ 43 ∧ 5*slack (4,4) ≤ 3 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*4 ≤ 43 ∧ 6*slack (4,4) ≤ 3 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*4 ≤ 43 ∧ 7*slack (4,4) ≤ 3 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*4 ≤ 43 ∧ 8*slack (4,4) ≤ 3 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 8 27 43 3 0 = [unpack 20 838860848]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 8 27 43 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 8 27 43 3 0) = [unpack 20 838860848]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub331 : enumerate (coreTypes.drop 4) 7 23 40 1 0 = [] := by decide +kernel

theorem sub332 : enumerate (coreTypes.drop 3) 8 27 43 3 0 = [unpack 21 13421773568] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 0 = [unpack 21 13421773568] := by
    have h : 0*4 ≤ 27 ∧ 0*3 ≤ 43 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 43 3 0).map (0::·) = [unpack 21 13421773568]
    rw [sub330]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*3 ≤ 43 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 7 23 40 1 0).map (1::·) = []
    rw [sub331]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 2 = [] := by
    have h : ¬ (2*4 ≤ 27 ∧ 2*3 ≤ 43 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*3 ≤ 43 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*3 ≤ 43 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*3 ≤ 43 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*3 ≤ 43 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*3 ≤ 43 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*3 ≤ 43 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 8 27 43 3 0 = [unpack 21 13421773568]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 8 27 43 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 8 27 43 3 0) = [unpack 21 13421773568]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub333 : enumerate (coreTypes.drop 3) 7 23 41 3 0 = [] := by decide +kernel

theorem sub334 : enumerate (coreTypes.drop 3) 6 19 39 3 0 = [] := by decide +kernel

theorem sub335 : enumerate (coreTypes.drop 3) 5 15 37 3 0 = [] := by decide +kernel

theorem sub336 : enumerate (coreTypes.drop 3) 4 11 35 3 0 = [] := by decide +kernel

theorem sub337 : enumerate (coreTypes.drop 3) 3 7 33 3 0 = [] := by decide +kernel

theorem sub338 : enumerate (coreTypes.drop 3) 2 3 31 3 0 = [] := by decide +kernel

theorem sub339 : enumerate (coreTypes.drop 2) 9 31 45 3 0 = [unpack 22 21474852864, unpack 22 85899358464, unpack 22 214748377089] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 0 = [unpack 22 21474852864, unpack 22 85899358464] := by
    have h : 0*4 ≤ 31 ∧ 0*2 ≤ 45 ∧ 0*slack (4,2) ≤ 3 ∧ 0*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 31 45 3 0).map (0::·) = [unpack 22 21474852864, unpack 22 85899358464]
    rw [sub327]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 1 = [unpack 22 214748377089] := by
    have h : 1*4 ≤ 31 ∧ 1*2 ≤ 45 ∧ 1*slack (4,2) ≤ 3 ∧ 1*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 27 43 3 0).map (1::·) = [unpack 22 214748377089]
    rw [sub332]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*2 ≤ 45 ∧ 2*slack (4,2) ≤ 3 ∧ 2*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 23 41 3 0).map (2::·) = []
    rw [sub333]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*2 ≤ 45 ∧ 3*slack (4,2) ≤ 3 ∧ 3*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 19 39 3 0).map (3::·) = []
    rw [sub334]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 4 = [] := by
    have h : 4*4 ≤ 31 ∧ 4*2 ≤ 45 ∧ 4*slack (4,2) ≤ 3 ∧ 4*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 15 37 3 0).map (4::·) = []
    rw [sub335]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*2 ≤ 45 ∧ 5*slack (4,2) ≤ 3 ∧ 5*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 11 35 3 0).map (5::·) = []
    rw [sub336]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*2 ≤ 45 ∧ 6*slack (4,2) ≤ 3 ∧ 6*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 7 33 3 0).map (6::·) = []
    rw [sub337]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*2 ≤ 45 ∧ 7*slack (4,2) ≤ 3 ∧ 7*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 3 31 3 0).map (7::·) = []
    rw [sub338]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*2 ≤ 45 ∧ 8*slack (4,2) ≤ 3 ∧ 8*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*2 ≤ 45 ∧ 9*slack (4,2) ≤ 3 ∧ 9*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 9 31 45 3 0 = [unpack 22 21474852864, unpack 22 85899358464, unpack 22 214748377089]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 9 31 45 3 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 9 31 45 3 0) = [unpack 22 21474852864, unpack 22 85899358464, unpack 22 214748377089]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel


end N5Reduction.Core28Histograms.Enum61
