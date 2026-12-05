import IndependentCore28Enum61Part05
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub340 : enumerate (coreTypes.drop 1) 10 36 49 4 1 = [unpack 23 210453790720, unpack 23 3298536325120, unpack 23 4503737066782720, unpack 23 274878238720, unpack 23 1305670385920, unpack 23 2336462536720, unpack 23 343597645825, unpack 23 1374389735425, unpack 23 3435974033425] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 0 = [unpack 23 210453790720, unpack 23 3298536325120, unpack 23 4503737066782720, unpack 23 274878238720, unpack 23 1305670385920, unpack 23 2336462536720] := by
    have h : 0*5 ≤ 36 ∧ 0*4 ≤ 49 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 10 36 49 4 1).map (0::·) = [unpack 23 210453790720, unpack 23 3298536325120, unpack 23 4503737066782720, unpack 23 274878238720, unpack 23 1305670385920, unpack 23 2336462536720]
    rw [sub314]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 1 = [unpack 23 343597645825, unpack 23 1374389735425, unpack 23 3435974033425] := by
    have h : 1*5 ≤ 36 ∧ 1*4 ≤ 49 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 9 31 45 3 0).map (1::·) = [unpack 23 343597645825, unpack 23 1374389735425, unpack 23 3435974033425]
    rw [sub339]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 2 = [] := by
    have h : ¬ (2*5 ≤ 36 ∧ 2*4 ≤ 49 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 3 = [] := by
    have h : ¬ (3*5 ≤ 36 ∧ 3*4 ≤ 49 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 4 = [] := by
    have h : ¬ (4*5 ≤ 36 ∧ 4*4 ≤ 49 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 5 = [] := by
    have h : ¬ (5*5 ≤ 36 ∧ 5*4 ≤ 49 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 6 = [] := by
    have h : ¬ (6*5 ≤ 36 ∧ 6*4 ≤ 49 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 7 = [] := by
    have h : ¬ (7*5 ≤ 36 ∧ 7*4 ≤ 49 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 8 = [] := by
    have h : ¬ (8*5 ≤ 36 ∧ 8*4 ≤ 49 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 9 = [] := by
    have h : ¬ (9*5 ≤ 36 ∧ 9*4 ≤ 49 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1 10 = [] := by
    have h : ¬ (10*5 ≤ 36 ∧ 10*4 ≤ 49 ∧ 10*slack (5,4) ≤ 4 ∧ 10*five (5,4) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 10 36 49 4 1 = [unpack 23 210453790720, unpack 23 3298536325120, unpack 23 4503737066782720, unpack 23 274878238720, unpack 23 1305670385920, unpack 23 2336462536720, unpack 23 343597645825, unpack 23 1374389735425, unpack 23 3435974033425]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 10 36 49 4 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 10 36 49 4 1) = [unpack 23 210453790720, unpack 23 3298536325120, unpack 23 4503737066782720, unpack 23 274878238720, unpack 23 1305670385920, unpack 23 2336462536720, unpack 23 343597645825, unpack 23 1374389735425, unpack 23 3435974033425]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub341 : enumerate (coreTypes.drop 6) 9 31 46 4 0 = [] := by decide +kernel

theorem sub342 : enumerate (coreTypes.drop 6) 8 27 41 4 0 = [] := by decide +kernel

theorem sub343 : enumerate (coreTypes.drop 6) 7 23 36 4 0 = [] := by decide +kernel

theorem sub344 : enumerate (coreTypes.drop 6) 6 19 31 4 0 = [] := by decide +kernel

theorem sub345 : enumerate (coreTypes.drop 6) 5 15 26 4 0 = [unpack 18 1310720] := by decide +kernel

theorem sub346 : enumerate (coreTypes.drop 6) 4 11 21 4 0 = [] := by decide +kernel

theorem sub347 : enumerate (coreTypes.drop 6) 3 7 16 4 0 = [] := by decide +kernel

theorem sub348 : enumerate (coreTypes.drop 6) 2 3 11 4 0 = [] := by decide +kernel

theorem sub349 : enumerate (coreTypes.drop 5) 9 31 46 4 0 = [unpack 19 20971524] := by
  have row0 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 0 = [] := by
    have h : 0*4 ≤ 31 ∧ 0*5 ≤ 46 ∧ 0*slack (4,5) ≤ 4 ∧ 0*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 9 31 46 4 0).map (0::·) = []
    rw [sub341]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 1 = [] := by
    have h : 1*4 ≤ 31 ∧ 1*5 ≤ 46 ∧ 1*slack (4,5) ≤ 4 ∧ 1*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 8 27 41 4 0).map (1::·) = []
    rw [sub342]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*5 ≤ 46 ∧ 2*slack (4,5) ≤ 4 ∧ 2*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 7 23 36 4 0).map (2::·) = []
    rw [sub343]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*5 ≤ 46 ∧ 3*slack (4,5) ≤ 4 ∧ 3*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 6 19 31 4 0).map (3::·) = []
    rw [sub344]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 4 = [unpack 19 20971524] := by
    have h : 4*4 ≤ 31 ∧ 4*5 ≤ 46 ∧ 4*slack (4,5) ≤ 4 ∧ 4*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 5 15 26 4 0).map (4::·) = [unpack 19 20971524]
    rw [sub345]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*5 ≤ 46 ∧ 5*slack (4,5) ≤ 4 ∧ 5*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 4 11 21 4 0).map (5::·) = []
    rw [sub346]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*5 ≤ 46 ∧ 6*slack (4,5) ≤ 4 ∧ 6*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 3 7 16 4 0).map (6::·) = []
    rw [sub347]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*5 ≤ 46 ∧ 7*slack (4,5) ≤ 4 ∧ 7*five (4,5) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 6) 2 3 11 4 0).map (7::·) = []
    rw [sub348]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*5 ≤ 46 ∧ 8*slack (4,5) ≤ 4 ∧ 8*five (4,5) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*5 ≤ 46 ∧ 9*slack (4,5) ≤ 4 ∧ 9*five (4,5) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,5)::coreTypes.drop 6) 9 31 46 4 0 = [unpack 19 20971524]
  rw [enumerate_step (4,5) (coreTypes.drop 6) 9 31 46 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,5) (coreTypes.drop 6) 9 31 46 4 0) = [unpack 19 20971524]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub350 : enumerate (coreTypes.drop 4) 9 31 46 4 0 = [unpack 20 335544384, unpack 20 587202609] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 0 = [unpack 20 335544384] := by
    have h : 0*4 ≤ 31 ∧ 0*4 ≤ 46 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 31 46 4 0).map (0::·) = [unpack 20 335544384]
    rw [sub349]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 1 = [unpack 20 587202609] := by
    have h : 1*4 ≤ 31 ∧ 1*4 ≤ 46 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 42 2 0).map (1::·) = [unpack 20 587202609]
    rw [sub269]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*4 ≤ 46 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 7 23 38 0 0).map (2::·) = []
    rw [sub270]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*4 ≤ 46 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*4 ≤ 46 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*4 ≤ 46 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*4 ≤ 46 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*4 ≤ 46 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*4 ≤ 46 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*4 ≤ 46 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 9 31 46 4 0 = [unpack 20 335544384, unpack 20 587202609]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 9 31 46 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 9 31 46 4 0) = [unpack 20 335544384, unpack 20 587202609]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub351 : enumerate (coreTypes.drop 4) 8 27 43 2 0 = [] := by decide +kernel

theorem sub352 : enumerate (coreTypes.drop 4) 7 23 40 0 0 = [] := by decide +kernel

theorem sub353 : enumerate (coreTypes.drop 3) 9 31 46 4 0 = [unpack 21 5368710144, unpack 21 9395241744] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 0 = [unpack 21 5368710144, unpack 21 9395241744] := by
    have h : 0*4 ≤ 31 ∧ 0*3 ≤ 46 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 31 46 4 0).map (0::·) = [unpack 21 5368710144, unpack 21 9395241744]
    rw [sub350]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 1 = [] := by
    have h : 1*4 ≤ 31 ∧ 1*3 ≤ 46 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 43 2 0).map (1::·) = []
    rw [sub351]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*3 ≤ 46 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 7 23 40 0 0).map (2::·) = []
    rw [sub352]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 3 = [] := by
    have h : ¬ (3*4 ≤ 31 ∧ 3*3 ≤ 46 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 4 = [] := by
    have h : ¬ (4*4 ≤ 31 ∧ 4*3 ≤ 46 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 5 = [] := by
    have h : ¬ (5*4 ≤ 31 ∧ 5*3 ≤ 46 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 6 = [] := by
    have h : ¬ (6*4 ≤ 31 ∧ 6*3 ≤ 46 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 7 = [] := by
    have h : ¬ (7*4 ≤ 31 ∧ 7*3 ≤ 46 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*3 ≤ 46 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*3 ≤ 46 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 31 46 4 0 = [unpack 21 5368710144, unpack 21 9395241744]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 31 46 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 31 46 4 0) = [unpack 21 5368710144, unpack 21 9395241744]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub354 : enumerate (coreTypes.drop 5) 8 27 44 4 0 = [unpack 19 68157443] := by decide +kernel

theorem sub355 : enumerate (coreTypes.drop 5) 7 23 40 2 0 = [] := by decide +kernel

theorem sub356 : enumerate (coreTypes.drop 5) 6 19 36 0 0 = [] := by decide +kernel

theorem sub357 : enumerate (coreTypes.drop 4) 8 27 44 4 0 = [unpack 20 1090519088] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 0 = [unpack 20 1090519088] := by
    have h : 0*4 ≤ 27 ∧ 0*4 ≤ 44 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 27 44 4 0).map (0::·) = [unpack 20 1090519088]
    rw [sub354]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*4 ≤ 44 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 7 23 40 2 0).map (1::·) = []
    rw [sub355]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 2 = [] := by
    have h : 2*4 ≤ 27 ∧ 2*4 ≤ 44 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 6 19 36 0 0).map (2::·) = []
    rw [sub356]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*4 ≤ 44 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*4 ≤ 44 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*4 ≤ 44 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*4 ≤ 44 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*4 ≤ 44 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*4 ≤ 44 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 8 27 44 4 0 = [unpack 20 1090519088]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 8 27 44 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 8 27 44 4 0) = [unpack 20 1090519088]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub358 : enumerate (coreTypes.drop 4) 7 23 41 2 0 = [] := by decide +kernel

theorem sub359 : enumerate (coreTypes.drop 4) 6 19 38 0 0 = [] := by decide +kernel

theorem sub360 : enumerate (coreTypes.drop 3) 8 27 44 4 0 = [unpack 21 17448305408] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 0 = [unpack 21 17448305408] := by
    have h : 0*4 ≤ 27 ∧ 0*3 ≤ 44 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 27 44 4 0).map (0::·) = [unpack 21 17448305408]
    rw [sub357]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 1 = [] := by
    have h : 1*4 ≤ 27 ∧ 1*3 ≤ 44 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 7 23 41 2 0).map (1::·) = []
    rw [sub358]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 2 = [] := by
    have h : 2*4 ≤ 27 ∧ 2*3 ≤ 44 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 6 19 38 0 0).map (2::·) = []
    rw [sub359]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 3 = [] := by
    have h : ¬ (3*4 ≤ 27 ∧ 3*3 ≤ 44 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 4 = [] := by
    have h : ¬ (4*4 ≤ 27 ∧ 4*3 ≤ 44 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 5 = [] := by
    have h : ¬ (5*4 ≤ 27 ∧ 5*3 ≤ 44 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 6 = [] := by
    have h : ¬ (6*4 ≤ 27 ∧ 6*3 ≤ 44 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 7 = [] := by
    have h : ¬ (7*4 ≤ 27 ∧ 7*3 ≤ 44 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 27 ∧ 8*3 ≤ 44 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 8 27 44 4 0 = [unpack 21 17448305408]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 8 27 44 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 8 27 44 4 0) = [unpack 21 17448305408]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8]
  first | rfl | decide +kernel

theorem sub361 : enumerate (coreTypes.drop 3) 7 23 42 4 0 = [] := by decide +kernel

theorem sub362 : enumerate (coreTypes.drop 3) 6 19 40 4 0 = [] := by decide +kernel

theorem sub363 : enumerate (coreTypes.drop 3) 5 15 38 4 0 = [] := by decide +kernel

theorem sub364 : enumerate (coreTypes.drop 3) 4 11 36 4 0 = [] := by decide +kernel

theorem sub365 : enumerate (coreTypes.drop 3) 3 7 34 4 0 = [] := by decide +kernel

theorem sub366 : enumerate (coreTypes.drop 3) 2 3 32 4 0 = [] := by decide +kernel

theorem sub367 : enumerate (coreTypes.drop 2) 9 31 46 4 0 = [unpack 22 85899362304, unpack 22 150323867904, unpack 22 279172886529] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 0 = [unpack 22 85899362304, unpack 22 150323867904] := by
    have h : 0*4 ≤ 31 ∧ 0*2 ≤ 46 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 31 46 4 0).map (0::·) = [unpack 22 85899362304, unpack 22 150323867904]
    rw [sub353]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 1 = [unpack 22 279172886529] := by
    have h : 1*4 ≤ 31 ∧ 1*2 ≤ 46 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 27 44 4 0).map (1::·) = [unpack 22 279172886529]
    rw [sub360]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*2 ≤ 46 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 23 42 4 0).map (2::·) = []
    rw [sub361]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*2 ≤ 46 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 19 40 4 0).map (3::·) = []
    rw [sub362]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 4 = [] := by
    have h : 4*4 ≤ 31 ∧ 4*2 ≤ 46 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 15 38 4 0).map (4::·) = []
    rw [sub363]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*2 ≤ 46 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 11 36 4 0).map (5::·) = []
    rw [sub364]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*2 ≤ 46 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 7 34 4 0).map (6::·) = []
    rw [sub365]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*2 ≤ 46 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 3 32 4 0).map (7::·) = []
    rw [sub366]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*2 ≤ 46 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*2 ≤ 46 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 9 31 46 4 0 = [unpack 22 85899362304, unpack 22 150323867904, unpack 22 279172886529]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 9 31 46 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 9 31 46 4 0) = [unpack 22 85899362304, unpack 22 150323867904, unpack 22 279172886529]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub368 : enumerate (coreTypes.drop 1) 9 31 46 4 0 = [unpack 23 1374389796864, unpack 23 2405181886464, unpack 23 4466766184464] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 0 = [unpack 23 1374389796864, unpack 23 2405181886464, unpack 23 4466766184464] := by
    have h : 0*5 ≤ 31 ∧ 0*4 ≤ 46 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 9 31 46 4 0).map (0::·) = [unpack 23 1374389796864, unpack 23 2405181886464, unpack 23 4466766184464]
    rw [sub367]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 1 = [] := by
    have h : ¬ (1*5 ≤ 31 ∧ 1*4 ≤ 46 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 2 = [] := by
    have h : ¬ (2*5 ≤ 31 ∧ 2*4 ≤ 46 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 3 = [] := by
    have h : ¬ (3*5 ≤ 31 ∧ 3*4 ≤ 46 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 4 = [] := by
    have h : ¬ (4*5 ≤ 31 ∧ 4*4 ≤ 46 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 5 = [] := by
    have h : ¬ (5*5 ≤ 31 ∧ 5*4 ≤ 46 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 6 = [] := by
    have h : ¬ (6*5 ≤ 31 ∧ 6*4 ≤ 46 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 7 = [] := by
    have h : ¬ (7*5 ≤ 31 ∧ 7*4 ≤ 46 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 8 = [] := by
    have h : ¬ (8*5 ≤ 31 ∧ 8*4 ≤ 46 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0 9 = [] := by
    have h : ¬ (9*5 ≤ 31 ∧ 9*4 ≤ 46 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 9 31 46 4 0 = [unpack 23 1374389796864, unpack 23 2405181886464, unpack 23 4466766184464]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 9 31 46 4 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 9 31 46 4 0) = [unpack 23 1374389796864, unpack 23 2405181886464, unpack 23 4466766184464]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub369 : enumerate (coreTypes.drop 0) 14 56 61 4 5 = [unpack 24 10555904, unpack 24 11535104, unpack 24 27328784, unpack 24 1099521069584, unpack 24 17592195482384, unpack 24 1099537842464, unpack 24 2199030661664, unpack 24 35184379429664, unpack 24 18691721789744, unpack 24 3298541175344, unpack 24 27332609, unpack 24 28311809, unpack 24 1099521073409, unpack 24 68729963009, unpack 24 1099521131009, unpack 24 17592195486209, unpack 24 1099537846289, unpack 24 1099789500689, unpack 24 17592212259089, unpack 24 2199031644689, unpack 24 18691705078289, unpack 24 2199047438369, unpack 24 35184396206369, unpack 24 3298541179169, unpack 24 19791215591969, unpack 24 3298557952049, unpack 24 5497561284929, unpack 24 68746739714, unpack 24 1099537907714, unpack 24 17592212262914, unpack 24 1103816032514, unpack 24 17592463917314, unpack 24 2199030726914, unpack 24 2199031648514, unpack 24 18691706061314, unpack 24 35184379494914, unpack 24 2199048421394, unpack 24 18691721854994, unpack 24 2267750072594, unpack 24 3298541240594, unpack 24 19791215595794, unpack 24 36283890008594, unpack 24 19791232368674, unpack 24 4398051754274, unpack 24 21990235701554, unpack 24 2199300079619, unpack 24 18691722838019, unpack 24 35184396271619, unpack 24 3298541244419, unpack 24 3298542223619, unpack 24 18760424489219, unpack 24 19791215657219, unpack 24 36283890012419, unpack 24 52776564425219, unpack 24 36283906785299, unpack 24 4398051758099, unpack 24 20890726170899, unpack 24 5497561350179, unpack 24 38482910118179, unpack 24 3367260651524, unpack 24 52776581201924, unpack 24 72059793068523524, unpack 24 4398051819524, unpack 24 20890726174724, unpack 24 37383400587524, unpack 24 5497562333204, unpack 24 21990235766804, unpack 24 54975584534804, unpack 24 21990236749829, unpack 24 38482910183429, unpack 24 71468258951429] := by
  have row0 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 0 = [unpack 24 10555904, unpack 24 11535104, unpack 24 27328784, unpack 24 1099521069584, unpack 24 17592195482384, unpack 24 1099537842464, unpack 24 2199030661664, unpack 24 35184379429664, unpack 24 18691721789744, unpack 24 3298541175344] := by
    have h : 0*5 ≤ 56 ∧ 0*3 ≤ 61 ∧ 0*slack (5,3) ≤ 4 ∧ 0*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 14 56 61 4 5).map (0::·) = [unpack 24 10555904, unpack 24 11535104, unpack 24 27328784, unpack 24 1099521069584, unpack 24 17592195482384, unpack 24 1099537842464, unpack 24 2199030661664, unpack 24 35184379429664, unpack 24 18691721789744, unpack 24 3298541175344]
    rw [sub66]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 1 = [unpack 24 27332609, unpack 24 28311809, unpack 24 1099521073409, unpack 24 68729963009, unpack 24 1099521131009, unpack 24 17592195486209, unpack 24 1099537846289, unpack 24 1099789500689, unpack 24 17592212259089, unpack 24 2199031644689, unpack 24 18691705078289, unpack 24 2199047438369, unpack 24 35184396206369, unpack 24 3298541179169, unpack 24 19791215591969, unpack 24 3298557952049, unpack 24 5497561284929] := by
    have h : 1*5 ≤ 56 ∧ 1*3 ≤ 61 ∧ 1*slack (5,3) ≤ 4 ∧ 1*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 13 51 58 4 4).map (1::·) = [unpack 24 27332609, unpack 24 28311809, unpack 24 1099521073409, unpack 24 68729963009, unpack 24 1099521131009, unpack 24 17592195486209, unpack 24 1099537846289, unpack 24 1099789500689, unpack 24 17592212259089, unpack 24 2199031644689, unpack 24 18691705078289, unpack 24 2199047438369, unpack 24 35184396206369, unpack 24 3298541179169, unpack 24 19791215591969, unpack 24 3298557952049, unpack 24 5497561284929]
    rw [sub138]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 2 = [unpack 24 68746739714, unpack 24 1099537907714, unpack 24 17592212262914, unpack 24 1103816032514, unpack 24 17592463917314, unpack 24 2199030726914, unpack 24 2199031648514, unpack 24 18691706061314, unpack 24 35184379494914, unpack 24 2199048421394, unpack 24 18691721854994, unpack 24 2267750072594, unpack 24 3298541240594, unpack 24 19791215595794, unpack 24 36283890008594, unpack 24 19791232368674, unpack 24 4398051754274, unpack 24 21990235701554] := by
    have h : 2*5 ≤ 56 ∧ 2*3 ≤ 61 ∧ 2*slack (5,3) ≤ 4 ∧ 2*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 12 46 55 4 3).map (2::·) = [unpack 24 68746739714, unpack 24 1099537907714, unpack 24 17592212262914, unpack 24 1103816032514, unpack 24 17592463917314, unpack 24 2199030726914, unpack 24 2199031648514, unpack 24 18691706061314, unpack 24 35184379494914, unpack 24 2199048421394, unpack 24 18691721854994, unpack 24 2267750072594, unpack 24 3298541240594, unpack 24 19791215595794, unpack 24 36283890008594, unpack 24 19791232368674, unpack 24 4398051754274, unpack 24 21990235701554]
    rw [sub210]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 3 = [unpack 24 2199300079619, unpack 24 18691722838019, unpack 24 35184396271619, unpack 24 3298541244419, unpack 24 3298542223619, unpack 24 18760424489219, unpack 24 19791215657219, unpack 24 36283890012419, unpack 24 52776564425219, unpack 24 36283906785299, unpack 24 4398051758099, unpack 24 20890726170899, unpack 24 5497561350179, unpack 24 38482910118179] := by
    have h : 3*5 ≤ 56 ∧ 3*3 ≤ 61 ∧ 3*slack (5,3) ≤ 4 ∧ 3*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 11 41 52 4 2).map (3::·) = [unpack 24 2199300079619, unpack 24 18691722838019, unpack 24 35184396271619, unpack 24 3298541244419, unpack 24 3298542223619, unpack 24 18760424489219, unpack 24 19791215657219, unpack 24 36283890012419, unpack 24 52776564425219, unpack 24 36283906785299, unpack 24 4398051758099, unpack 24 20890726170899, unpack 24 5497561350179, unpack 24 38482910118179]
    rw [sub281]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 4 = [unpack 24 3367260651524, unpack 24 52776581201924, unpack 24 72059793068523524, unpack 24 4398051819524, unpack 24 20890726174724, unpack 24 37383400587524, unpack 24 5497562333204, unpack 24 21990235766804, unpack 24 54975584534804] := by
    have h : 4*5 ≤ 56 ∧ 4*3 ≤ 61 ∧ 4*slack (5,3) ≤ 4 ∧ 4*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 10 36 49 4 1).map (4::·) = [unpack 24 3367260651524, unpack 24 52776581201924, unpack 24 72059793068523524, unpack 24 4398051819524, unpack 24 20890726174724, unpack 24 37383400587524, unpack 24 5497562333204, unpack 24 21990235766804, unpack 24 54975584534804]
    rw [sub340]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 5 = [unpack 24 21990236749829, unpack 24 38482910183429, unpack 24 71468258951429] := by
    have h : 5*5 ≤ 56 ∧ 5*3 ≤ 61 ∧ 5*slack (5,3) ≤ 4 ∧ 5*five (5,3) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 1) 9 31 46 4 0).map (5::·) = [unpack 24 21990236749829, unpack 24 38482910183429, unpack 24 71468258951429]
    rw [sub368]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 6 = [] := by
    have h : ¬ (6*5 ≤ 56 ∧ 6*3 ≤ 61 ∧ 6*slack (5,3) ≤ 4 ∧ 6*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 7 = [] := by
    have h : ¬ (7*5 ≤ 56 ∧ 7*3 ≤ 61 ∧ 7*slack (5,3) ≤ 4 ∧ 7*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 8 = [] := by
    have h : ¬ (8*5 ≤ 56 ∧ 8*3 ≤ 61 ∧ 8*slack (5,3) ≤ 4 ∧ 8*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 9 = [] := by
    have h : ¬ (9*5 ≤ 56 ∧ 9*3 ≤ 61 ∧ 9*slack (5,3) ≤ 4 ∧ 9*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 10 = [] := by
    have h : ¬ (10*5 ≤ 56 ∧ 10*3 ≤ 61 ∧ 10*slack (5,3) ≤ 4 ∧ 10*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 11 = [] := by
    have h : ¬ (11*5 ≤ 56 ∧ 11*3 ≤ 61 ∧ 11*slack (5,3) ≤ 4 ∧ 11*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 12 = [] := by
    have h : ¬ (12*5 ≤ 56 ∧ 12*3 ≤ 61 ∧ 12*slack (5,3) ≤ 4 ∧ 12*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row13 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 13 = [] := by
    have h : ¬ (13*5 ≤ 56 ∧ 13*3 ≤ 61 ∧ 13*slack (5,3) ≤ 4 ∧ 13*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row14 : enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5 14 = [] := by
    have h : ¬ (14*5 ≤ 56 ∧ 14*3 ≤ 61 ∧ 14*slack (5,3) ≤ 4 ∧ 14*five (5,3) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,3)::coreTypes.drop 1) 14 56 61 4 5 = [unpack 24 10555904, unpack 24 11535104, unpack 24 27328784, unpack 24 1099521069584, unpack 24 17592195482384, unpack 24 1099537842464, unpack 24 2199030661664, unpack 24 35184379429664, unpack 24 18691721789744, unpack 24 3298541175344, unpack 24 27332609, unpack 24 28311809, unpack 24 1099521073409, unpack 24 68729963009, unpack 24 1099521131009, unpack 24 17592195486209, unpack 24 1099537846289, unpack 24 1099789500689, unpack 24 17592212259089, unpack 24 2199031644689, unpack 24 18691705078289, unpack 24 2199047438369, unpack 24 35184396206369, unpack 24 3298541179169, unpack 24 19791215591969, unpack 24 3298557952049, unpack 24 5497561284929, unpack 24 68746739714, unpack 24 1099537907714, unpack 24 17592212262914, unpack 24 1103816032514, unpack 24 17592463917314, unpack 24 2199030726914, unpack 24 2199031648514, unpack 24 18691706061314, unpack 24 35184379494914, unpack 24 2199048421394, unpack 24 18691721854994, unpack 24 2267750072594, unpack 24 3298541240594, unpack 24 19791215595794, unpack 24 36283890008594, unpack 24 19791232368674, unpack 24 4398051754274, unpack 24 21990235701554, unpack 24 2199300079619, unpack 24 18691722838019, unpack 24 35184396271619, unpack 24 3298541244419, unpack 24 3298542223619, unpack 24 18760424489219, unpack 24 19791215657219, unpack 24 36283890012419, unpack 24 52776564425219, unpack 24 36283906785299, unpack 24 4398051758099, unpack 24 20890726170899, unpack 24 5497561350179, unpack 24 38482910118179, unpack 24 3367260651524, unpack 24 52776581201924, unpack 24 72059793068523524, unpack 24 4398051819524, unpack 24 20890726174724, unpack 24 37383400587524, unpack 24 5497562333204, unpack 24 21990235766804, unpack 24 54975584534804, unpack 24 21990236749829, unpack 24 38482910183429, unpack 24 71468258951429]
  rw [enumerate_step (5,3) (coreTypes.drop 1) 14 56 61 4 5 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].flatMap (enumerateBranch (5,3) (coreTypes.drop 1) 14 56 61 4 5) = [unpack 24 10555904, unpack 24 11535104, unpack 24 27328784, unpack 24 1099521069584, unpack 24 17592195482384, unpack 24 1099537842464, unpack 24 2199030661664, unpack 24 35184379429664, unpack 24 18691721789744, unpack 24 3298541175344, unpack 24 27332609, unpack 24 28311809, unpack 24 1099521073409, unpack 24 68729963009, unpack 24 1099521131009, unpack 24 17592195486209, unpack 24 1099537846289, unpack 24 1099789500689, unpack 24 17592212259089, unpack 24 2199031644689, unpack 24 18691705078289, unpack 24 2199047438369, unpack 24 35184396206369, unpack 24 3298541179169, unpack 24 19791215591969, unpack 24 3298557952049, unpack 24 5497561284929, unpack 24 68746739714, unpack 24 1099537907714, unpack 24 17592212262914, unpack 24 1103816032514, unpack 24 17592463917314, unpack 24 2199030726914, unpack 24 2199031648514, unpack 24 18691706061314, unpack 24 35184379494914, unpack 24 2199048421394, unpack 24 18691721854994, unpack 24 2267750072594, unpack 24 3298541240594, unpack 24 19791215595794, unpack 24 36283890008594, unpack 24 19791232368674, unpack 24 4398051754274, unpack 24 21990235701554, unpack 24 2199300079619, unpack 24 18691722838019, unpack 24 35184396271619, unpack 24 3298541244419, unpack 24 3298542223619, unpack 24 18760424489219, unpack 24 19791215657219, unpack 24 36283890012419, unpack 24 52776564425219, unpack 24 36283906785299, unpack 24 4398051758099, unpack 24 20890726170899, unpack 24 5497561350179, unpack 24 38482910118179, unpack 24 3367260651524, unpack 24 52776581201924, unpack 24 72059793068523524, unpack 24 4398051819524, unpack 24 20890726174724, unpack 24 37383400587524, unpack 24 5497562333204, unpack 24 21990235766804, unpack 24 54975584534804, unpack 24 21990236749829, unpack 24 38482910183429, unpack 24 71468258951429]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14]
  first | rfl | decide +kernel


end N5Reduction.Core28Histograms.Enum61
