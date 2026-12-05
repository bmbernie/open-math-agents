import IndependentCore28Screen
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub0 : enumerate (coreTypes.drop 3) 14 56 61 4 5 = [] := by decide +kernel

theorem sub1 : enumerate (coreTypes.drop 3) 13 52 59 4 5 = [] := by decide +kernel

theorem sub2 : enumerate (coreTypes.drop 3) 12 48 57 4 5 = [unpack 21 2577] := by decide +kernel

theorem sub3 : enumerate (coreTypes.drop 3) 11 44 55 4 5 = [unpack 21 2816] := by decide +kernel

theorem sub4 : enumerate (coreTypes.drop 3) 10 40 53 4 5 = [] := by decide +kernel

theorem sub5 : enumerate (coreTypes.drop 3) 9 36 51 4 5 = [] := by decide +kernel

theorem sub6 : enumerate (coreTypes.drop 3) 8 32 49 4 5 = [] := by decide +kernel

theorem sub7 : enumerate (coreTypes.drop 3) 7 28 47 4 5 = [] := by decide +kernel

theorem sub8 : enumerate (coreTypes.drop 3) 6 24 45 4 5 = [] := by decide +kernel

theorem sub9 : enumerate (coreTypes.drop 3) 5 20 43 4 5 = [] := by decide +kernel

theorem sub10 : enumerate (coreTypes.drop 3) 4 16 41 4 5 = [] := by decide +kernel

theorem sub11 : enumerate (coreTypes.drop 3) 3 12 39 4 5 = [] := by decide +kernel

theorem sub12 : enumerate (coreTypes.drop 3) 2 8 37 4 5 = [] := by decide +kernel

theorem sub13 : enumerate (coreTypes.drop 3) 1 4 35 4 5 = [] := by decide +kernel

theorem sub14 : enumerate (coreTypes.drop 3) 0 0 33 4 5 = [] := by decide +kernel

theorem sub15 : enumerate (coreTypes.drop 2) 14 56 61 4 5 = [unpack 22 41234, unpack 22 45059] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 0 = [] := by
    have h : 0*4 ≤ 56 ∧ 0*2 ≤ 61 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 14 56 61 4 5).map (0::·) = []
    rw [sub0]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 1 = [] := by
    have h : 1*4 ≤ 56 ∧ 1*2 ≤ 61 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 13 52 59 4 5).map (1::·) = []
    rw [sub1]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 2 = [unpack 22 41234] := by
    have h : 2*4 ≤ 56 ∧ 2*2 ≤ 61 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 48 57 4 5).map (2::·) = [unpack 22 41234]
    rw [sub2]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 3 = [unpack 22 45059] := by
    have h : 3*4 ≤ 56 ∧ 3*2 ≤ 61 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 44 55 4 5).map (3::·) = [unpack 22 45059]
    rw [sub3]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 4 = [] := by
    have h : 4*4 ≤ 56 ∧ 4*2 ≤ 61 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 40 53 4 5).map (4::·) = []
    rw [sub4]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 5 = [] := by
    have h : 5*4 ≤ 56 ∧ 5*2 ≤ 61 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 36 51 4 5).map (5::·) = []
    rw [sub5]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 6 = [] := by
    have h : 6*4 ≤ 56 ∧ 6*2 ≤ 61 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 32 49 4 5).map (6::·) = []
    rw [sub6]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 7 = [] := by
    have h : 7*4 ≤ 56 ∧ 7*2 ≤ 61 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 28 47 4 5).map (7::·) = []
    rw [sub7]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 8 = [] := by
    have h : 8*4 ≤ 56 ∧ 8*2 ≤ 61 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 24 45 4 5).map (8::·) = []
    rw [sub8]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 9 = [] := by
    have h : 9*4 ≤ 56 ∧ 9*2 ≤ 61 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 20 43 4 5).map (9::·) = []
    rw [sub9]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 10 = [] := by
    have h : 10*4 ≤ 56 ∧ 10*2 ≤ 61 ∧ 10*slack (4,2) ≤ 4 ∧ 10*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 16 41 4 5).map (10::·) = []
    rw [sub10]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 11 = [] := by
    have h : 11*4 ≤ 56 ∧ 11*2 ≤ 61 ∧ 11*slack (4,2) ≤ 4 ∧ 11*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 12 39 4 5).map (11::·) = []
    rw [sub11]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 12 = [] := by
    have h : 12*4 ≤ 56 ∧ 12*2 ≤ 61 ∧ 12*slack (4,2) ≤ 4 ∧ 12*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 8 37 4 5).map (12::·) = []
    rw [sub12]
    first | rfl | decide +kernel
  have row13 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 13 = [] := by
    have h : 13*4 ≤ 56 ∧ 13*2 ≤ 61 ∧ 13*slack (4,2) ≤ 4 ∧ 13*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 4 35 4 5).map (13::·) = []
    rw [sub13]
    first | rfl | decide +kernel
  have row14 : enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5 14 = [] := by
    have h : 14*4 ≤ 56 ∧ 14*2 ≤ 61 ∧ 14*slack (4,2) ≤ 4 ∧ 14*five (4,2) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 0 0 33 4 5).map (14::·) = []
    rw [sub14]
    first | rfl | decide +kernel
  change enumerate ((4,2)::coreTypes.drop 3) 14 56 61 4 5 = [unpack 22 41234, unpack 22 45059]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 14 56 61 4 5 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 14 56 61 4 5) = [unpack 22 41234, unpack 22 45059]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14]
  first | rfl | decide +kernel

theorem sub16 : enumerate (coreTypes.drop 3) 13 51 57 3 4 = [] := by decide +kernel

theorem sub17 : enumerate (coreTypes.drop 3) 12 47 55 3 4 = [unpack 21 6672] := by decide +kernel

theorem sub18 : enumerate (coreTypes.drop 3) 11 43 53 3 4 = [unpack 21 268437761] := by decide +kernel

theorem sub19 : enumerate (coreTypes.drop 3) 10 39 51 3 4 = [unpack 21 4294969600] := by decide +kernel

theorem sub20 : enumerate (coreTypes.drop 3) 9 35 49 3 4 = [] := by decide +kernel

theorem sub21 : enumerate (coreTypes.drop 3) 8 31 47 3 4 = [] := by decide +kernel

theorem sub22 : enumerate (coreTypes.drop 3) 7 27 45 3 4 = [] := by decide +kernel

theorem sub23 : enumerate (coreTypes.drop 3) 6 23 43 3 4 = [] := by decide +kernel

theorem sub24 : enumerate (coreTypes.drop 3) 5 19 41 3 4 = [] := by decide +kernel

theorem sub25 : enumerate (coreTypes.drop 3) 4 15 39 3 4 = [] := by decide +kernel

theorem sub26 : enumerate (coreTypes.drop 3) 3 11 37 3 4 = [] := by decide +kernel

theorem sub27 : enumerate (coreTypes.drop 3) 2 7 35 3 4 = [] := by decide +kernel

theorem sub28 : enumerate (coreTypes.drop 3) 1 3 33 3 4 = [] := by decide +kernel

theorem sub29 : enumerate (coreTypes.drop 2) 13 51 57 3 4 = [unpack 22 106753, unpack 22 4295004178, unpack 22 68719513603] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 0 = [] := by
    have h : 0*4 ≤ 51 ∧ 0*2 ≤ 57 ∧ 0*slack (4,2) ≤ 3 ∧ 0*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 13 51 57 3 4).map (0::·) = []
    rw [sub16]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 1 = [unpack 22 106753] := by
    have h : 1*4 ≤ 51 ∧ 1*2 ≤ 57 ∧ 1*slack (4,2) ≤ 3 ∧ 1*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 47 55 3 4).map (1::·) = [unpack 22 106753]
    rw [sub17]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 2 = [unpack 22 4295004178] := by
    have h : 2*4 ≤ 51 ∧ 2*2 ≤ 57 ∧ 2*slack (4,2) ≤ 3 ∧ 2*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 43 53 3 4).map (2::·) = [unpack 22 4295004178]
    rw [sub18]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 3 = [unpack 22 68719513603] := by
    have h : 3*4 ≤ 51 ∧ 3*2 ≤ 57 ∧ 3*slack (4,2) ≤ 3 ∧ 3*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 39 51 3 4).map (3::·) = [unpack 22 68719513603]
    rw [sub19]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 4 = [] := by
    have h : 4*4 ≤ 51 ∧ 4*2 ≤ 57 ∧ 4*slack (4,2) ≤ 3 ∧ 4*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 35 49 3 4).map (4::·) = []
    rw [sub20]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 5 = [] := by
    have h : 5*4 ≤ 51 ∧ 5*2 ≤ 57 ∧ 5*slack (4,2) ≤ 3 ∧ 5*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 31 47 3 4).map (5::·) = []
    rw [sub21]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 6 = [] := by
    have h : 6*4 ≤ 51 ∧ 6*2 ≤ 57 ∧ 6*slack (4,2) ≤ 3 ∧ 6*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 27 45 3 4).map (6::·) = []
    rw [sub22]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 7 = [] := by
    have h : 7*4 ≤ 51 ∧ 7*2 ≤ 57 ∧ 7*slack (4,2) ≤ 3 ∧ 7*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 23 43 3 4).map (7::·) = []
    rw [sub23]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 8 = [] := by
    have h : 8*4 ≤ 51 ∧ 8*2 ≤ 57 ∧ 8*slack (4,2) ≤ 3 ∧ 8*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 19 41 3 4).map (8::·) = []
    rw [sub24]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 9 = [] := by
    have h : 9*4 ≤ 51 ∧ 9*2 ≤ 57 ∧ 9*slack (4,2) ≤ 3 ∧ 9*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 15 39 3 4).map (9::·) = []
    rw [sub25]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 10 = [] := by
    have h : 10*4 ≤ 51 ∧ 10*2 ≤ 57 ∧ 10*slack (4,2) ≤ 3 ∧ 10*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 11 37 3 4).map (10::·) = []
    rw [sub26]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 11 = [] := by
    have h : 11*4 ≤ 51 ∧ 11*2 ≤ 57 ∧ 11*slack (4,2) ≤ 3 ∧ 11*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 7 35 3 4).map (11::·) = []
    rw [sub27]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 12 = [] := by
    have h : 12*4 ≤ 51 ∧ 12*2 ≤ 57 ∧ 12*slack (4,2) ≤ 3 ∧ 12*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 3 33 3 4).map (12::·) = []
    rw [sub28]
    first | rfl | decide +kernel
  have row13 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4 13 = [] := by
    have h : ¬ (13*4 ≤ 51 ∧ 13*2 ≤ 57 ∧ 13*slack (4,2) ≤ 3 ∧ 13*five (4,2) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 13 51 57 3 4 = [unpack 22 106753, unpack 22 4295004178, unpack 22 68719513603]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 13 51 57 3 4 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 13 51 57 3 4) = [unpack 22 106753, unpack 22 4295004178, unpack 22 68719513603]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13]
  first | rfl | decide +kernel

theorem sub30 : enumerate (coreTypes.drop 3) 12 46 53 2 3 = [] := by decide +kernel

theorem sub31 : enumerate (coreTypes.drop 3) 11 42 51 2 3 = [unpack 21 268441856] := by decide +kernel

theorem sub32 : enumerate (coreTypes.drop 3) 10 38 49 2 3 = [unpack 21 536872720] := by decide +kernel

theorem sub33 : enumerate (coreTypes.drop 3) 9 34 47 2 3 = [unpack 21 8589936384] := by decide +kernel

theorem sub34 : enumerate (coreTypes.drop 3) 8 30 45 2 3 = [] := by decide +kernel

theorem sub35 : enumerate (coreTypes.drop 3) 7 26 43 2 3 = [] := by decide +kernel

theorem sub36 : enumerate (coreTypes.drop 3) 6 22 41 2 3 = [] := by decide +kernel

theorem sub37 : enumerate (coreTypes.drop 3) 5 18 39 2 3 = [] := by decide +kernel

theorem sub38 : enumerate (coreTypes.drop 3) 4 14 37 2 3 = [] := by decide +kernel

theorem sub39 : enumerate (coreTypes.drop 3) 3 10 35 2 3 = [] := by decide +kernel

theorem sub40 : enumerate (coreTypes.drop 3) 2 6 33 2 3 = [] := by decide +kernel

theorem sub41 : enumerate (coreTypes.drop 3) 1 2 31 2 3 = [] := by decide +kernel

theorem sub42 : enumerate (coreTypes.drop 2) 12 46 53 2 3 = [unpack 22 4295069697, unpack 22 8589963522, unpack 22 137438982147] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 0 = [] := by
    have h : 0*4 ≤ 46 ∧ 0*2 ≤ 53 ∧ 0*slack (4,2) ≤ 2 ∧ 0*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 46 53 2 3).map (0::·) = []
    rw [sub30]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 1 = [unpack 22 4295069697] := by
    have h : 1*4 ≤ 46 ∧ 1*2 ≤ 53 ∧ 1*slack (4,2) ≤ 2 ∧ 1*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 42 51 2 3).map (1::·) = [unpack 22 4295069697]
    rw [sub31]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 2 = [unpack 22 8589963522] := by
    have h : 2*4 ≤ 46 ∧ 2*2 ≤ 53 ∧ 2*slack (4,2) ≤ 2 ∧ 2*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 38 49 2 3).map (2::·) = [unpack 22 8589963522]
    rw [sub32]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 3 = [unpack 22 137438982147] := by
    have h : 3*4 ≤ 46 ∧ 3*2 ≤ 53 ∧ 3*slack (4,2) ≤ 2 ∧ 3*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 34 47 2 3).map (3::·) = [unpack 22 137438982147]
    rw [sub33]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 4 = [] := by
    have h : 4*4 ≤ 46 ∧ 4*2 ≤ 53 ∧ 4*slack (4,2) ≤ 2 ∧ 4*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 30 45 2 3).map (4::·) = []
    rw [sub34]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 5 = [] := by
    have h : 5*4 ≤ 46 ∧ 5*2 ≤ 53 ∧ 5*slack (4,2) ≤ 2 ∧ 5*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 26 43 2 3).map (5::·) = []
    rw [sub35]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 6 = [] := by
    have h : 6*4 ≤ 46 ∧ 6*2 ≤ 53 ∧ 6*slack (4,2) ≤ 2 ∧ 6*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 22 41 2 3).map (6::·) = []
    rw [sub36]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 7 = [] := by
    have h : 7*4 ≤ 46 ∧ 7*2 ≤ 53 ∧ 7*slack (4,2) ≤ 2 ∧ 7*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 18 39 2 3).map (7::·) = []
    rw [sub37]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 8 = [] := by
    have h : 8*4 ≤ 46 ∧ 8*2 ≤ 53 ∧ 8*slack (4,2) ≤ 2 ∧ 8*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 14 37 2 3).map (8::·) = []
    rw [sub38]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 9 = [] := by
    have h : 9*4 ≤ 46 ∧ 9*2 ≤ 53 ∧ 9*slack (4,2) ≤ 2 ∧ 9*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 10 35 2 3).map (9::·) = []
    rw [sub39]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 10 = [] := by
    have h : 10*4 ≤ 46 ∧ 10*2 ≤ 53 ∧ 10*slack (4,2) ≤ 2 ∧ 10*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 6 33 2 3).map (10::·) = []
    rw [sub40]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 11 = [] := by
    have h : 11*4 ≤ 46 ∧ 11*2 ≤ 53 ∧ 11*slack (4,2) ≤ 2 ∧ 11*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 2 31 2 3).map (11::·) = []
    rw [sub41]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3 12 = [] := by
    have h : ¬ (12*4 ≤ 46 ∧ 12*2 ≤ 53 ∧ 12*slack (4,2) ≤ 2 ∧ 12*five (4,2) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 12 46 53 2 3 = [unpack 22 4295069697, unpack 22 8589963522, unpack 22 137438982147]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 12 46 53 2 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 12 46 53 2 3) = [unpack 22 4295069697, unpack 22 8589963522, unpack 22 137438982147]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub43 : enumerate (coreTypes.drop 3) 11 41 49 1 2 = [] := by decide +kernel

theorem sub44 : enumerate (coreTypes.drop 3) 10 37 47 1 2 = [unpack 21 4563408640] := by decide +kernel

theorem sub45 : enumerate (coreTypes.drop 3) 9 33 45 1 2 = [unpack 21 805307904] := by decide +kernel

theorem sub46 : enumerate (coreTypes.drop 3) 8 29 43 1 2 = [] := by decide +kernel

theorem sub47 : enumerate (coreTypes.drop 3) 7 25 41 1 2 = [] := by decide +kernel

theorem sub48 : enumerate (coreTypes.drop 3) 6 21 39 1 2 = [] := by decide +kernel

theorem sub49 : enumerate (coreTypes.drop 3) 5 17 37 1 2 = [] := by decide +kernel

theorem sub50 : enumerate (coreTypes.drop 3) 4 13 35 1 2 = [] := by decide +kernel

theorem sub51 : enumerate (coreTypes.drop 3) 3 9 33 1 2 = [] := by decide +kernel

theorem sub52 : enumerate (coreTypes.drop 3) 2 5 31 1 2 = [] := by decide +kernel

theorem sub53 : enumerate (coreTypes.drop 3) 1 1 29 1 2 = [] := by decide +kernel

theorem sub54 : enumerate (coreTypes.drop 2) 11 41 49 1 2 = [unpack 22 73014538241, unpack 22 12884926466] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 0 = [] := by
    have h : 0*4 ≤ 41 ∧ 0*2 ≤ 49 ∧ 0*slack (4,2) ≤ 1 ∧ 0*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 41 49 1 2).map (0::·) = []
    rw [sub43]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 1 = [unpack 22 73014538241] := by
    have h : 1*4 ≤ 41 ∧ 1*2 ≤ 49 ∧ 1*slack (4,2) ≤ 1 ∧ 1*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 37 47 1 2).map (1::·) = [unpack 22 73014538241]
    rw [sub44]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 2 = [unpack 22 12884926466] := by
    have h : 2*4 ≤ 41 ∧ 2*2 ≤ 49 ∧ 2*slack (4,2) ≤ 1 ∧ 2*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 33 45 1 2).map (2::·) = [unpack 22 12884926466]
    rw [sub45]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 3 = [] := by
    have h : 3*4 ≤ 41 ∧ 3*2 ≤ 49 ∧ 3*slack (4,2) ≤ 1 ∧ 3*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 29 43 1 2).map (3::·) = []
    rw [sub46]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 4 = [] := by
    have h : 4*4 ≤ 41 ∧ 4*2 ≤ 49 ∧ 4*slack (4,2) ≤ 1 ∧ 4*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 25 41 1 2).map (4::·) = []
    rw [sub47]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 5 = [] := by
    have h : 5*4 ≤ 41 ∧ 5*2 ≤ 49 ∧ 5*slack (4,2) ≤ 1 ∧ 5*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 21 39 1 2).map (5::·) = []
    rw [sub48]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 6 = [] := by
    have h : 6*4 ≤ 41 ∧ 6*2 ≤ 49 ∧ 6*slack (4,2) ≤ 1 ∧ 6*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 17 37 1 2).map (6::·) = []
    rw [sub49]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 7 = [] := by
    have h : 7*4 ≤ 41 ∧ 7*2 ≤ 49 ∧ 7*slack (4,2) ≤ 1 ∧ 7*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 13 35 1 2).map (7::·) = []
    rw [sub50]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 8 = [] := by
    have h : 8*4 ≤ 41 ∧ 8*2 ≤ 49 ∧ 8*slack (4,2) ≤ 1 ∧ 8*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 9 33 1 2).map (8::·) = []
    rw [sub51]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 9 = [] := by
    have h : 9*4 ≤ 41 ∧ 9*2 ≤ 49 ∧ 9*slack (4,2) ≤ 1 ∧ 9*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 5 31 1 2).map (9::·) = []
    rw [sub52]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 10 = [] := by
    have h : 10*4 ≤ 41 ∧ 10*2 ≤ 49 ∧ 10*slack (4,2) ≤ 1 ∧ 10*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 1 29 1 2).map (10::·) = []
    rw [sub53]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*2 ≤ 49 ∧ 11*slack (4,2) ≤ 1 ∧ 11*five (4,2) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 11 41 49 1 2 = [unpack 22 73014538241, unpack 22 12884926466]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 11 41 49 1 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 11 41 49 1 2) = [unpack 22 73014538241, unpack 22 12884926466]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub55 : enumerate (coreTypes.drop 3) 10 36 45 0 1 = [] := by decide +kernel

theorem sub56 : enumerate (coreTypes.drop 3) 9 32 43 0 1 = [] := by decide +kernel

theorem sub57 : enumerate (coreTypes.drop 3) 8 28 41 0 1 = [] := by decide +kernel

theorem sub58 : enumerate (coreTypes.drop 3) 7 24 39 0 1 = [] := by decide +kernel

theorem sub59 : enumerate (coreTypes.drop 3) 6 20 37 0 1 = [] := by decide +kernel

theorem sub60 : enumerate (coreTypes.drop 3) 5 16 35 0 1 = [] := by decide +kernel

theorem sub61 : enumerate (coreTypes.drop 3) 4 12 33 0 1 = [] := by decide +kernel

theorem sub62 : enumerate (coreTypes.drop 3) 3 8 31 0 1 = [] := by decide +kernel

theorem sub63 : enumerate (coreTypes.drop 3) 2 4 29 0 1 = [] := by decide +kernel

theorem sub64 : enumerate (coreTypes.drop 3) 1 0 27 0 1 = [] := by decide +kernel

theorem sub65 : enumerate (coreTypes.drop 2) 10 36 45 0 1 = [] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 0 = [] := by
    have h : 0*4 ≤ 36 ∧ 0*2 ≤ 45 ∧ 0*slack (4,2) ≤ 0 ∧ 0*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 36 45 0 1).map (0::·) = []
    rw [sub55]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*2 ≤ 45 ∧ 1*slack (4,2) ≤ 0 ∧ 1*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 32 43 0 1).map (1::·) = []
    rw [sub56]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*2 ≤ 45 ∧ 2*slack (4,2) ≤ 0 ∧ 2*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 28 41 0 1).map (2::·) = []
    rw [sub57]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*2 ≤ 45 ∧ 3*slack (4,2) ≤ 0 ∧ 3*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 24 39 0 1).map (3::·) = []
    rw [sub58]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*2 ≤ 45 ∧ 4*slack (4,2) ≤ 0 ∧ 4*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 20 37 0 1).map (4::·) = []
    rw [sub59]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*2 ≤ 45 ∧ 5*slack (4,2) ≤ 0 ∧ 5*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 16 35 0 1).map (5::·) = []
    rw [sub60]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 6 = [] := by
    have h : 6*4 ≤ 36 ∧ 6*2 ≤ 45 ∧ 6*slack (4,2) ≤ 0 ∧ 6*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 12 33 0 1).map (6::·) = []
    rw [sub61]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*2 ≤ 45 ∧ 7*slack (4,2) ≤ 0 ∧ 7*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 8 31 0 1).map (7::·) = []
    rw [sub62]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*2 ≤ 45 ∧ 8*slack (4,2) ≤ 0 ∧ 8*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 4 29 0 1).map (8::·) = []
    rw [sub63]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*2 ≤ 45 ∧ 9*slack (4,2) ≤ 0 ∧ 9*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 0 27 0 1).map (9::·) = []
    rw [sub64]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*2 ≤ 45 ∧ 10*slack (4,2) ≤ 0 ∧ 10*five (4,2) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 10 36 45 0 1 = []
  rw [enumerate_step (4,2) (coreTypes.drop 3) 10 36 45 0 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 10 36 45 0 1) = []
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub66 : enumerate (coreTypes.drop 1) 14 56 61 4 5 = [unpack 23 659744, unpack 23 720944, unpack 23 1708049, unpack 23 68720066849, unpack 23 1099512217649, unpack 23 68721115154, unpack 23 137439416354, unpack 23 2199023714354, unpack 23 1168232611859, unpack 23 206158823459] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 0 = [unpack 23 659744, unpack 23 720944] := by
    have h : 0*5 ≤ 56 ∧ 0*4 ≤ 61 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 14 56 61 4 5).map (0::·) = [unpack 23 659744, unpack 23 720944]
    rw [sub15]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 1 = [unpack 23 1708049, unpack 23 68720066849, unpack 23 1099512217649] := by
    have h : 1*5 ≤ 56 ∧ 1*4 ≤ 61 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 13 51 57 3 4).map (1::·) = [unpack 23 1708049, unpack 23 68720066849, unpack 23 1099512217649]
    rw [sub29]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 2 = [unpack 23 68721115154, unpack 23 137439416354, unpack 23 2199023714354] := by
    have h : 2*5 ≤ 56 ∧ 2*4 ≤ 61 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 12 46 53 2 3).map (2::·) = [unpack 23 68721115154, unpack 23 137439416354, unpack 23 2199023714354]
    rw [sub42]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 3 = [unpack 23 1168232611859, unpack 23 206158823459] := by
    have h : 3*5 ≤ 56 ∧ 3*4 ≤ 61 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 11 41 49 1 2).map (3::·) = [unpack 23 1168232611859, unpack 23 206158823459]
    rw [sub54]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 4 = [] := by
    have h : 4*5 ≤ 56 ∧ 4*4 ≤ 61 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 5 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 10 36 45 0 1).map (4::·) = []
    rw [sub65]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 5 = [] := by
    have h : ¬ (5*5 ≤ 56 ∧ 5*4 ≤ 61 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 6 = [] := by
    have h : ¬ (6*5 ≤ 56 ∧ 6*4 ≤ 61 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 7 = [] := by
    have h : ¬ (7*5 ≤ 56 ∧ 7*4 ≤ 61 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 8 = [] := by
    have h : ¬ (8*5 ≤ 56 ∧ 8*4 ≤ 61 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 9 = [] := by
    have h : ¬ (9*5 ≤ 56 ∧ 9*4 ≤ 61 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 10 = [] := by
    have h : ¬ (10*5 ≤ 56 ∧ 10*4 ≤ 61 ∧ 10*slack (5,4) ≤ 4 ∧ 10*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 11 = [] := by
    have h : ¬ (11*5 ≤ 56 ∧ 11*4 ≤ 61 ∧ 11*slack (5,4) ≤ 4 ∧ 11*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 12 = [] := by
    have h : ¬ (12*5 ≤ 56 ∧ 12*4 ≤ 61 ∧ 12*slack (5,4) ≤ 4 ∧ 12*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row13 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 13 = [] := by
    have h : ¬ (13*5 ≤ 56 ∧ 13*4 ≤ 61 ∧ 13*slack (5,4) ≤ 4 ∧ 13*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  have row14 : enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5 14 = [] := by
    have h : ¬ (14*5 ≤ 56 ∧ 14*4 ≤ 61 ∧ 14*slack (5,4) ≤ 4 ∧ 14*five (5,4) ≤ 5) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 14 56 61 4 5 = [unpack 23 659744, unpack 23 720944, unpack 23 1708049, unpack 23 68720066849, unpack 23 1099512217649, unpack 23 68721115154, unpack 23 137439416354, unpack 23 2199023714354, unpack 23 1168232611859, unpack 23 206158823459]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 14 56 61 4 5 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 14 56 61 4 5) = [unpack 23 659744, unpack 23 720944, unpack 23 1708049, unpack 23 68720066849, unpack 23 1099512217649, unpack 23 68721115154, unpack 23 137439416354, unpack 23 2199023714354, unpack 23 1168232611859, unpack 23 206158823459]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14]
  first | rfl | decide +kernel

theorem sub67 : enumerate (coreTypes.drop 3) 13 51 58 4 4 = [unpack 21 6673] := by decide +kernel

theorem sub68 : enumerate (coreTypes.drop 4) 12 47 56 4 4 = [unpack 20 432] := by decide +kernel

theorem sub69 : enumerate (coreTypes.drop 4) 11 43 53 2 4 = [] := by decide +kernel

theorem sub70 : enumerate (coreTypes.drop 4) 10 39 50 0 4 = [unpack 20 16777360] := by decide +kernel

theorem sub71 : enumerate (coreTypes.drop 3) 12 47 56 4 4 = [unpack 21 6912, unpack 21 268437762] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 0 = [unpack 21 6912] := by
    have h : 0*4 ≤ 47 ∧ 0*3 ≤ 56 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 12 47 56 4 4).map (0::·) = [unpack 21 6912]
    rw [sub68]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 1 = [] := by
    have h : 1*4 ≤ 47 ∧ 1*3 ≤ 56 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 43 53 2 4).map (1::·) = []
    rw [sub69]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 2 = [unpack 21 268437762] := by
    have h : 2*4 ≤ 47 ∧ 2*3 ≤ 56 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 39 50 0 4).map (2::·) = [unpack 21 268437762]
    rw [sub70]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 3 = [] := by
    have h : ¬ (3*4 ≤ 47 ∧ 3*3 ≤ 56 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 4 = [] := by
    have h : ¬ (4*4 ≤ 47 ∧ 4*3 ≤ 56 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 5 = [] := by
    have h : ¬ (5*4 ≤ 47 ∧ 5*3 ≤ 56 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 6 = [] := by
    have h : ¬ (6*4 ≤ 47 ∧ 6*3 ≤ 56 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 7 = [] := by
    have h : ¬ (7*4 ≤ 47 ∧ 7*3 ≤ 56 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 8 = [] := by
    have h : ¬ (8*4 ≤ 47 ∧ 8*3 ≤ 56 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 9 = [] := by
    have h : ¬ (9*4 ≤ 47 ∧ 9*3 ≤ 56 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 10 = [] := by
    have h : ¬ (10*4 ≤ 47 ∧ 10*3 ≤ 56 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 11 = [] := by
    have h : ¬ (11*4 ≤ 47 ∧ 11*3 ≤ 56 ∧ 11*slack (4,3) ≤ 4 ∧ 11*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4 12 = [] := by
    have h : ¬ (12*4 ≤ 47 ∧ 12*3 ≤ 56 ∧ 12*slack (4,3) ≤ 4 ∧ 12*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 12 47 56 4 4 = [unpack 21 6912, unpack 21 268437762]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 12 47 56 4 4 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 12 47 56 4 4) = [unpack 21 6912, unpack 21 268437762]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub72 : enumerate (coreTypes.drop 4) 11 43 54 4 4 = [unpack 20 1048736, unpack 20 16777361] := by decide +kernel

theorem sub73 : enumerate (coreTypes.drop 4) 10 39 51 2 4 = [unpack 20 268435600] := by decide +kernel

theorem sub74 : enumerate (coreTypes.drop 4) 9 35 48 0 4 = [] := by decide +kernel

theorem sub75 : enumerate (coreTypes.drop 3) 11 43 54 4 4 = [unpack 21 16779776, unpack 21 268437776, unpack 21 4294969601] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 0 = [unpack 21 16779776, unpack 21 268437776] := by
    have h : 0*4 ≤ 43 ∧ 0*3 ≤ 54 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 43 54 4 4).map (0::·) = [unpack 21 16779776, unpack 21 268437776]
    rw [sub72]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 1 = [unpack 21 4294969601] := by
    have h : 1*4 ≤ 43 ∧ 1*3 ≤ 54 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 39 51 2 4).map (1::·) = [unpack 21 4294969601]
    rw [sub73]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 2 = [] := by
    have h : 2*4 ≤ 43 ∧ 2*3 ≤ 54 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 35 48 0 4).map (2::·) = []
    rw [sub74]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 3 = [] := by
    have h : ¬ (3*4 ≤ 43 ∧ 3*3 ≤ 54 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 4 = [] := by
    have h : ¬ (4*4 ≤ 43 ∧ 4*3 ≤ 54 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 5 = [] := by
    have h : ¬ (5*4 ≤ 43 ∧ 5*3 ≤ 54 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 6 = [] := by
    have h : ¬ (6*4 ≤ 43 ∧ 6*3 ≤ 54 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 7 = [] := by
    have h : ¬ (7*4 ≤ 43 ∧ 7*3 ≤ 54 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 8 = [] := by
    have h : ¬ (8*4 ≤ 43 ∧ 8*3 ≤ 54 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 9 = [] := by
    have h : ¬ (9*4 ≤ 43 ∧ 9*3 ≤ 54 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 10 = [] := by
    have h : ¬ (10*4 ≤ 43 ∧ 10*3 ≤ 54 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4 11 = [] := by
    have h : ¬ (11*4 ≤ 43 ∧ 11*3 ≤ 54 ∧ 11*slack (4,3) ≤ 4 ∧ 11*five (4,3) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 43 54 4 4 = [unpack 21 16779776, unpack 21 268437776, unpack 21 4294969601]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 43 54 4 4 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 43 54 4 4) = [unpack 21 16779776, unpack 21 268437776, unpack 21 4294969601]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub76 : enumerate (coreTypes.drop 3) 10 39 52 4 4 = [] := by decide +kernel

theorem sub77 : enumerate (coreTypes.drop 3) 9 35 50 4 4 = [] := by decide +kernel

theorem sub78 : enumerate (coreTypes.drop 3) 8 31 48 4 4 = [] := by decide +kernel

theorem sub79 : enumerate (coreTypes.drop 3) 7 27 46 4 4 = [] := by decide +kernel

theorem sub80 : enumerate (coreTypes.drop 3) 6 23 44 4 4 = [] := by decide +kernel

theorem sub81 : enumerate (coreTypes.drop 3) 5 19 42 4 4 = [] := by decide +kernel

theorem sub82 : enumerate (coreTypes.drop 3) 4 15 40 4 4 = [] := by decide +kernel

theorem sub83 : enumerate (coreTypes.drop 3) 3 11 38 4 4 = [] := by decide +kernel

theorem sub84 : enumerate (coreTypes.drop 3) 2 7 36 4 4 = [] := by decide +kernel

theorem sub85 : enumerate (coreTypes.drop 3) 1 3 34 4 4 = [] := by decide +kernel


end N5Reduction.Core28Histograms.Enum61
