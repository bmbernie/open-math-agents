import IndependentCore28Enum61Part00
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub86 : enumerate (coreTypes.drop 2) 13 51 58 4 4 = [unpack 22 106768, unpack 22 110593, unpack 22 4295004193, unpack 22 268476418, unpack 22 4295004418, unpack 22 68719513618] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 0 = [unpack 22 106768] := by
    have h : 0*4 ≤ 51 ∧ 0*2 ≤ 58 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 13 51 58 4 4).map (0::·) = [unpack 22 106768]
    rw [sub67]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 1 = [unpack 22 110593, unpack 22 4295004193] := by
    have h : 1*4 ≤ 51 ∧ 1*2 ≤ 58 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 47 56 4 4).map (1::·) = [unpack 22 110593, unpack 22 4295004193]
    rw [sub71]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 2 = [unpack 22 268476418, unpack 22 4295004418, unpack 22 68719513618] := by
    have h : 2*4 ≤ 51 ∧ 2*2 ≤ 58 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 43 54 4 4).map (2::·) = [unpack 22 268476418, unpack 22 4295004418, unpack 22 68719513618]
    rw [sub75]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 3 = [] := by
    have h : 3*4 ≤ 51 ∧ 3*2 ≤ 58 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 39 52 4 4).map (3::·) = []
    rw [sub76]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 4 = [] := by
    have h : 4*4 ≤ 51 ∧ 4*2 ≤ 58 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 35 50 4 4).map (4::·) = []
    rw [sub77]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 5 = [] := by
    have h : 5*4 ≤ 51 ∧ 5*2 ≤ 58 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 31 48 4 4).map (5::·) = []
    rw [sub78]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 6 = [] := by
    have h : 6*4 ≤ 51 ∧ 6*2 ≤ 58 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 27 46 4 4).map (6::·) = []
    rw [sub79]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 7 = [] := by
    have h : 7*4 ≤ 51 ∧ 7*2 ≤ 58 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 23 44 4 4).map (7::·) = []
    rw [sub80]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 8 = [] := by
    have h : 8*4 ≤ 51 ∧ 8*2 ≤ 58 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 19 42 4 4).map (8::·) = []
    rw [sub81]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 9 = [] := by
    have h : 9*4 ≤ 51 ∧ 9*2 ≤ 58 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 15 40 4 4).map (9::·) = []
    rw [sub82]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 10 = [] := by
    have h : 10*4 ≤ 51 ∧ 10*2 ≤ 58 ∧ 10*slack (4,2) ≤ 4 ∧ 10*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 11 38 4 4).map (10::·) = []
    rw [sub83]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 11 = [] := by
    have h : 11*4 ≤ 51 ∧ 11*2 ≤ 58 ∧ 11*slack (4,2) ≤ 4 ∧ 11*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 7 36 4 4).map (11::·) = []
    rw [sub84]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 12 = [] := by
    have h : 12*4 ≤ 51 ∧ 12*2 ≤ 58 ∧ 12*slack (4,2) ≤ 4 ∧ 12*five (4,2) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 3 34 4 4).map (12::·) = []
    rw [sub85]
    first | rfl | decide +kernel
  have row13 : enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4 13 = [] := by
    have h : ¬ (13*4 ≤ 51 ∧ 13*2 ≤ 58 ∧ 13*slack (4,2) ≤ 4 ∧ 13*five (4,2) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 13 51 58 4 4 = [unpack 22 106768, unpack 22 110593, unpack 22 4295004193, unpack 22 268476418, unpack 22 4295004418, unpack 22 68719513618]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 13 51 58 4 4 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 13 51 58 4 4) = [unpack 22 106768, unpack 22 110593, unpack 22 4295004193, unpack 22 268476418, unpack 22 4295004418, unpack 22 68719513618]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13]
  first | rfl | decide +kernel

theorem sub87 : enumerate (coreTypes.drop 3) 12 46 54 3 3 = [unpack 21 268441857] := by decide +kernel

theorem sub88 : enumerate (coreTypes.drop 4) 11 42 52 3 3 = [unpack 20 16781456, unpack 20 268435856] := by decide +kernel

theorem sub89 : enumerate (coreTypes.drop 4) 10 38 49 1 3 = [] := by decide +kernel

theorem sub90 : enumerate (coreTypes.drop 3) 11 42 52 3 3 = [unpack 21 268503296, unpack 21 4294973696] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 0 = [unpack 21 268503296, unpack 21 4294973696] := by
    have h : 0*4 ≤ 42 ∧ 0*3 ≤ 52 ∧ 0*slack (4,3) ≤ 3 ∧ 0*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 42 52 3 3).map (0::·) = [unpack 21 268503296, unpack 21 4294973696]
    rw [sub88]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 1 = [] := by
    have h : 1*4 ≤ 42 ∧ 1*3 ≤ 52 ∧ 1*slack (4,3) ≤ 3 ∧ 1*five (4,3) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 38 49 1 3).map (1::·) = []
    rw [sub89]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 2 = [] := by
    have h : ¬ (2*4 ≤ 42 ∧ 2*3 ≤ 52 ∧ 2*slack (4,3) ≤ 3 ∧ 2*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 3 = [] := by
    have h : ¬ (3*4 ≤ 42 ∧ 3*3 ≤ 52 ∧ 3*slack (4,3) ≤ 3 ∧ 3*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 4 = [] := by
    have h : ¬ (4*4 ≤ 42 ∧ 4*3 ≤ 52 ∧ 4*slack (4,3) ≤ 3 ∧ 4*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 5 = [] := by
    have h : ¬ (5*4 ≤ 42 ∧ 5*3 ≤ 52 ∧ 5*slack (4,3) ≤ 3 ∧ 5*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 6 = [] := by
    have h : ¬ (6*4 ≤ 42 ∧ 6*3 ≤ 52 ∧ 6*slack (4,3) ≤ 3 ∧ 6*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 7 = [] := by
    have h : ¬ (7*4 ≤ 42 ∧ 7*3 ≤ 52 ∧ 7*slack (4,3) ≤ 3 ∧ 7*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 8 = [] := by
    have h : ¬ (8*4 ≤ 42 ∧ 8*3 ≤ 52 ∧ 8*slack (4,3) ≤ 3 ∧ 8*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 9 = [] := by
    have h : ¬ (9*4 ≤ 42 ∧ 9*3 ≤ 52 ∧ 9*slack (4,3) ≤ 3 ∧ 9*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 10 = [] := by
    have h : ¬ (10*4 ≤ 42 ∧ 10*3 ≤ 52 ∧ 10*slack (4,3) ≤ 3 ∧ 10*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3 11 = [] := by
    have h : ¬ (11*4 ≤ 42 ∧ 11*3 ≤ 52 ∧ 11*slack (4,3) ≤ 3 ∧ 11*five (4,3) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 42 52 3 3 = [unpack 21 268503296, unpack 21 4294973696]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 42 52 3 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 42 52 3 3) = [unpack 21 268503296, unpack 21 4294973696]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub91 : enumerate (coreTypes.drop 3) 10 38 50 3 3 = [unpack 21 536872960, unpack 21 4563404560] := by decide +kernel

theorem sub92 : enumerate (coreTypes.drop 3) 9 34 48 3 3 = [] := by decide +kernel

theorem sub93 : enumerate (coreTypes.drop 3) 8 30 46 3 3 = [] := by decide +kernel

theorem sub94 : enumerate (coreTypes.drop 3) 7 26 44 3 3 = [] := by decide +kernel

theorem sub95 : enumerate (coreTypes.drop 3) 6 22 42 3 3 = [] := by decide +kernel

theorem sub96 : enumerate (coreTypes.drop 3) 5 18 40 3 3 = [] := by decide +kernel

theorem sub97 : enumerate (coreTypes.drop 3) 4 14 38 3 3 = [] := by decide +kernel

theorem sub98 : enumerate (coreTypes.drop 3) 3 10 36 3 3 = [] := by decide +kernel

theorem sub99 : enumerate (coreTypes.drop 3) 2 6 34 3 3 = [] := by decide +kernel

theorem sub100 : enumerate (coreTypes.drop 3) 1 2 32 3 3 = [] := by decide +kernel

theorem sub101 : enumerate (coreTypes.drop 2) 12 46 54 3 3 = [unpack 22 4295069712, unpack 22 4296052737, unpack 22 68719579137, unpack 22 8589967362, unpack 22 73014472962] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 0 = [unpack 22 4295069712] := by
    have h : 0*4 ≤ 46 ∧ 0*2 ≤ 54 ∧ 0*slack (4,2) ≤ 3 ∧ 0*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 12 46 54 3 3).map (0::·) = [unpack 22 4295069712]
    rw [sub87]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 1 = [unpack 22 4296052737, unpack 22 68719579137] := by
    have h : 1*4 ≤ 46 ∧ 1*2 ≤ 54 ∧ 1*slack (4,2) ≤ 3 ∧ 1*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 42 52 3 3).map (1::·) = [unpack 22 4296052737, unpack 22 68719579137]
    rw [sub90]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 2 = [unpack 22 8589967362, unpack 22 73014472962] := by
    have h : 2*4 ≤ 46 ∧ 2*2 ≤ 54 ∧ 2*slack (4,2) ≤ 3 ∧ 2*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 38 50 3 3).map (2::·) = [unpack 22 8589967362, unpack 22 73014472962]
    rw [sub91]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 3 = [] := by
    have h : 3*4 ≤ 46 ∧ 3*2 ≤ 54 ∧ 3*slack (4,2) ≤ 3 ∧ 3*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 34 48 3 3).map (3::·) = []
    rw [sub92]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 4 = [] := by
    have h : 4*4 ≤ 46 ∧ 4*2 ≤ 54 ∧ 4*slack (4,2) ≤ 3 ∧ 4*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 30 46 3 3).map (4::·) = []
    rw [sub93]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 5 = [] := by
    have h : 5*4 ≤ 46 ∧ 5*2 ≤ 54 ∧ 5*slack (4,2) ≤ 3 ∧ 5*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 26 44 3 3).map (5::·) = []
    rw [sub94]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 6 = [] := by
    have h : 6*4 ≤ 46 ∧ 6*2 ≤ 54 ∧ 6*slack (4,2) ≤ 3 ∧ 6*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 22 42 3 3).map (6::·) = []
    rw [sub95]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 7 = [] := by
    have h : 7*4 ≤ 46 ∧ 7*2 ≤ 54 ∧ 7*slack (4,2) ≤ 3 ∧ 7*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 18 40 3 3).map (7::·) = []
    rw [sub96]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 8 = [] := by
    have h : 8*4 ≤ 46 ∧ 8*2 ≤ 54 ∧ 8*slack (4,2) ≤ 3 ∧ 8*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 14 38 3 3).map (8::·) = []
    rw [sub97]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 9 = [] := by
    have h : 9*4 ≤ 46 ∧ 9*2 ≤ 54 ∧ 9*slack (4,2) ≤ 3 ∧ 9*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 10 36 3 3).map (9::·) = []
    rw [sub98]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 10 = [] := by
    have h : 10*4 ≤ 46 ∧ 10*2 ≤ 54 ∧ 10*slack (4,2) ≤ 3 ∧ 10*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 6 34 3 3).map (10::·) = []
    rw [sub99]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 11 = [] := by
    have h : 11*4 ≤ 46 ∧ 11*2 ≤ 54 ∧ 11*slack (4,2) ≤ 3 ∧ 11*five (4,2) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 2 32 3 3).map (11::·) = []
    rw [sub100]
    first | rfl | decide +kernel
  have row12 : enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3 12 = [] := by
    have h : ¬ (12*4 ≤ 46 ∧ 12*2 ≤ 54 ∧ 12*slack (4,2) ≤ 3 ∧ 12*five (4,2) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 12 46 54 3 3 = [unpack 22 4295069712, unpack 22 4296052737, unpack 22 68719579137, unpack 22 8589967362, unpack 22 73014472962]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 12 46 54 3 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 12 46 54 3 3) = [unpack 22 4295069712, unpack 22 4296052737, unpack 22 68719579137, unpack 22 8589967362, unpack 22 73014472962]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub102 : enumerate (coreTypes.drop 4) 11 41 50 2 2 = [unpack 20 33554801] := by decide +kernel

theorem sub103 : enumerate (coreTypes.drop 4) 10 37 47 0 2 = [] := by decide +kernel

theorem sub104 : enumerate (coreTypes.drop 3) 11 41 50 2 2 = [unpack 21 536876816] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 0 = [unpack 21 536876816] := by
    have h : 0*4 ≤ 41 ∧ 0*3 ≤ 50 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 41 50 2 2).map (0::·) = [unpack 21 536876816]
    rw [sub102]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 1 = [] := by
    have h : 1*4 ≤ 41 ∧ 1*3 ≤ 50 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 47 0 2).map (1::·) = []
    rw [sub103]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 2 = [] := by
    have h : ¬ (2*4 ≤ 41 ∧ 2*3 ≤ 50 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 3 = [] := by
    have h : ¬ (3*4 ≤ 41 ∧ 3*3 ≤ 50 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 4 = [] := by
    have h : ¬ (4*4 ≤ 41 ∧ 4*3 ≤ 50 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 5 = [] := by
    have h : ¬ (5*4 ≤ 41 ∧ 5*3 ≤ 50 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 6 = [] := by
    have h : ¬ (6*4 ≤ 41 ∧ 6*3 ≤ 50 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 7 = [] := by
    have h : ¬ (7*4 ≤ 41 ∧ 7*3 ≤ 50 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 8 = [] := by
    have h : ¬ (8*4 ≤ 41 ∧ 8*3 ≤ 50 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 9 = [] := by
    have h : ¬ (9*4 ≤ 41 ∧ 9*3 ≤ 50 ∧ 9*slack (4,3) ≤ 2 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 10 = [] := by
    have h : ¬ (10*4 ≤ 41 ∧ 10*3 ≤ 50 ∧ 10*slack (4,3) ≤ 2 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*3 ≤ 50 ∧ 11*slack (4,3) ≤ 2 ∧ 11*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 41 50 2 2 = [unpack 21 536876816]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 41 50 2 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 41 50 2 2) = [unpack 21 536876816]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub105 : enumerate (coreTypes.drop 4) 10 37 48 2 2 = [unpack 20 536871280] := by decide +kernel

theorem sub106 : enumerate (coreTypes.drop 4) 9 33 45 0 2 = [unpack 20 50331744] := by decide +kernel

theorem sub107 : enumerate (coreTypes.drop 3) 10 37 48 2 2 = [unpack 21 8589940480, unpack 21 805307905] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 0 = [unpack 21 8589940480] := by
    have h : 0*4 ≤ 37 ∧ 0*3 ≤ 48 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 48 2 2).map (0::·) = [unpack 21 8589940480]
    rw [sub105]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 1 = [unpack 21 805307905] := by
    have h : 1*4 ≤ 37 ∧ 1*3 ≤ 48 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 33 45 0 2).map (1::·) = [unpack 21 805307905]
    rw [sub106]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 2 = [] := by
    have h : ¬ (2*4 ≤ 37 ∧ 2*3 ≤ 48 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 3 = [] := by
    have h : ¬ (3*4 ≤ 37 ∧ 3*3 ≤ 48 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 4 = [] := by
    have h : ¬ (4*4 ≤ 37 ∧ 4*3 ≤ 48 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 5 = [] := by
    have h : ¬ (5*4 ≤ 37 ∧ 5*3 ≤ 48 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 6 = [] := by
    have h : ¬ (6*4 ≤ 37 ∧ 6*3 ≤ 48 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 7 = [] := by
    have h : ¬ (7*4 ≤ 37 ∧ 7*3 ≤ 48 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 8 = [] := by
    have h : ¬ (8*4 ≤ 37 ∧ 8*3 ≤ 48 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 9 = [] := by
    have h : ¬ (9*4 ≤ 37 ∧ 9*3 ≤ 48 ∧ 9*slack (4,3) ≤ 2 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2 10 = [] := by
    have h : ¬ (10*4 ≤ 37 ∧ 10*3 ≤ 48 ∧ 10*slack (4,3) ≤ 2 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 37 48 2 2 = [unpack 21 8589940480, unpack 21 805307905]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 37 48 2 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 37 48 2 2) = [unpack 21 8589940480, unpack 21 805307905]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub108 : enumerate (coreTypes.drop 3) 9 33 46 2 2 = [unpack 21 4831839744] := by decide +kernel

theorem sub109 : enumerate (coreTypes.drop 3) 8 29 44 2 2 = [] := by decide +kernel

theorem sub110 : enumerate (coreTypes.drop 3) 7 25 42 2 2 = [] := by decide +kernel

theorem sub111 : enumerate (coreTypes.drop 3) 6 21 40 2 2 = [] := by decide +kernel

theorem sub112 : enumerate (coreTypes.drop 3) 5 17 38 2 2 = [] := by decide +kernel

theorem sub113 : enumerate (coreTypes.drop 3) 4 13 36 2 2 = [] := by decide +kernel

theorem sub114 : enumerate (coreTypes.drop 3) 3 9 34 2 2 = [] := by decide +kernel

theorem sub115 : enumerate (coreTypes.drop 3) 2 5 32 2 2 = [] := by decide +kernel

theorem sub116 : enumerate (coreTypes.drop 3) 1 1 30 2 2 = [] := by decide +kernel

theorem sub117 : enumerate (coreTypes.drop 2) 11 41 50 2 2 = [unpack 22 8590029056, unpack 22 137439047681, unpack 22 12884926481, unpack 22 77309435906] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 0 = [unpack 22 8590029056] := by
    have h : 0*4 ≤ 41 ∧ 0*2 ≤ 50 ∧ 0*slack (4,2) ≤ 2 ∧ 0*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 41 50 2 2).map (0::·) = [unpack 22 8590029056]
    rw [sub104]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 1 = [unpack 22 137439047681, unpack 22 12884926481] := by
    have h : 1*4 ≤ 41 ∧ 1*2 ≤ 50 ∧ 1*slack (4,2) ≤ 2 ∧ 1*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 37 48 2 2).map (1::·) = [unpack 22 137439047681, unpack 22 12884926481]
    rw [sub107]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 2 = [unpack 22 77309435906] := by
    have h : 2*4 ≤ 41 ∧ 2*2 ≤ 50 ∧ 2*slack (4,2) ≤ 2 ∧ 2*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 33 46 2 2).map (2::·) = [unpack 22 77309435906]
    rw [sub108]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 3 = [] := by
    have h : 3*4 ≤ 41 ∧ 3*2 ≤ 50 ∧ 3*slack (4,2) ≤ 2 ∧ 3*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 29 44 2 2).map (3::·) = []
    rw [sub109]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 4 = [] := by
    have h : 4*4 ≤ 41 ∧ 4*2 ≤ 50 ∧ 4*slack (4,2) ≤ 2 ∧ 4*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 25 42 2 2).map (4::·) = []
    rw [sub110]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 5 = [] := by
    have h : 5*4 ≤ 41 ∧ 5*2 ≤ 50 ∧ 5*slack (4,2) ≤ 2 ∧ 5*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 21 40 2 2).map (5::·) = []
    rw [sub111]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 6 = [] := by
    have h : 6*4 ≤ 41 ∧ 6*2 ≤ 50 ∧ 6*slack (4,2) ≤ 2 ∧ 6*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 17 38 2 2).map (6::·) = []
    rw [sub112]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 7 = [] := by
    have h : 7*4 ≤ 41 ∧ 7*2 ≤ 50 ∧ 7*slack (4,2) ≤ 2 ∧ 7*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 13 36 2 2).map (7::·) = []
    rw [sub113]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 8 = [] := by
    have h : 8*4 ≤ 41 ∧ 8*2 ≤ 50 ∧ 8*slack (4,2) ≤ 2 ∧ 8*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 9 34 2 2).map (8::·) = []
    rw [sub114]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 9 = [] := by
    have h : 9*4 ≤ 41 ∧ 9*2 ≤ 50 ∧ 9*slack (4,2) ≤ 2 ∧ 9*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 5 32 2 2).map (9::·) = []
    rw [sub115]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 10 = [] := by
    have h : 10*4 ≤ 41 ∧ 10*2 ≤ 50 ∧ 10*slack (4,2) ≤ 2 ∧ 10*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 1 30 2 2).map (10::·) = []
    rw [sub116]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*2 ≤ 50 ∧ 11*slack (4,2) ≤ 2 ∧ 11*five (4,2) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 11 41 50 2 2 = [unpack 22 8590029056, unpack 22 137439047681, unpack 22 12884926481, unpack 22 77309435906]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 11 41 50 2 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 11 41 50 2 2) = [unpack 22 8590029056, unpack 22 137439047681, unpack 22 12884926481, unpack 22 77309435906]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub118 : enumerate (coreTypes.drop 3) 10 36 46 1 1 = [unpack 21 805312000] := by decide +kernel

theorem sub119 : enumerate (coreTypes.drop 3) 9 32 44 1 1 = [] := by decide +kernel

theorem sub120 : enumerate (coreTypes.drop 3) 8 28 42 1 1 = [] := by decide +kernel

theorem sub121 : enumerate (coreTypes.drop 3) 7 24 40 1 1 = [] := by decide +kernel

theorem sub122 : enumerate (coreTypes.drop 3) 6 20 38 1 1 = [] := by decide +kernel

theorem sub123 : enumerate (coreTypes.drop 3) 5 16 36 1 1 = [] := by decide +kernel

theorem sub124 : enumerate (coreTypes.drop 3) 4 12 34 1 1 = [] := by decide +kernel

theorem sub125 : enumerate (coreTypes.drop 3) 3 8 32 1 1 = [] := by decide +kernel

theorem sub126 : enumerate (coreTypes.drop 3) 2 4 30 1 1 = [] := by decide +kernel

theorem sub127 : enumerate (coreTypes.drop 3) 1 0 28 1 1 = [] := by decide +kernel

theorem sub128 : enumerate (coreTypes.drop 2) 10 36 46 1 1 = [unpack 22 12884992000] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 0 = [unpack 22 12884992000] := by
    have h : 0*4 ≤ 36 ∧ 0*2 ≤ 46 ∧ 0*slack (4,2) ≤ 1 ∧ 0*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 36 46 1 1).map (0::·) = [unpack 22 12884992000]
    rw [sub118]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*2 ≤ 46 ∧ 1*slack (4,2) ≤ 1 ∧ 1*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 32 44 1 1).map (1::·) = []
    rw [sub119]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*2 ≤ 46 ∧ 2*slack (4,2) ≤ 1 ∧ 2*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 28 42 1 1).map (2::·) = []
    rw [sub120]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*2 ≤ 46 ∧ 3*slack (4,2) ≤ 1 ∧ 3*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 24 40 1 1).map (3::·) = []
    rw [sub121]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*2 ≤ 46 ∧ 4*slack (4,2) ≤ 1 ∧ 4*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 20 38 1 1).map (4::·) = []
    rw [sub122]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*2 ≤ 46 ∧ 5*slack (4,2) ≤ 1 ∧ 5*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 16 36 1 1).map (5::·) = []
    rw [sub123]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 6 = [] := by
    have h : 6*4 ≤ 36 ∧ 6*2 ≤ 46 ∧ 6*slack (4,2) ≤ 1 ∧ 6*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 12 34 1 1).map (6::·) = []
    rw [sub124]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*2 ≤ 46 ∧ 7*slack (4,2) ≤ 1 ∧ 7*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 8 32 1 1).map (7::·) = []
    rw [sub125]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*2 ≤ 46 ∧ 8*slack (4,2) ≤ 1 ∧ 8*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 4 30 1 1).map (8::·) = []
    rw [sub126]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*2 ≤ 46 ∧ 9*slack (4,2) ≤ 1 ∧ 9*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 0 28 1 1).map (9::·) = []
    rw [sub127]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*2 ≤ 46 ∧ 10*slack (4,2) ≤ 1 ∧ 10*five (4,2) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 10 36 46 1 1 = [unpack 22 12884992000]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 10 36 46 1 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 10 36 46 1 1) = [unpack 22 12884992000]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub129 : enumerate (coreTypes.drop 3) 9 31 42 0 0 = [] := by decide +kernel

theorem sub130 : enumerate (coreTypes.drop 3) 8 27 40 0 0 = [unpack 21 1342178048] := by decide +kernel

theorem sub131 : enumerate (coreTypes.drop 3) 7 23 38 0 0 = [] := by decide +kernel

theorem sub132 : enumerate (coreTypes.drop 3) 6 19 36 0 0 = [] := by decide +kernel

theorem sub133 : enumerate (coreTypes.drop 3) 5 15 34 0 0 = [] := by decide +kernel

theorem sub134 : enumerate (coreTypes.drop 3) 4 11 32 0 0 = [] := by decide +kernel

theorem sub135 : enumerate (coreTypes.drop 3) 3 7 30 0 0 = [] := by decide +kernel

theorem sub136 : enumerate (coreTypes.drop 3) 2 3 28 0 0 = [] := by decide +kernel

theorem sub137 : enumerate (coreTypes.drop 2) 9 31 42 0 0 = [unpack 22 21474848769] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 0 = [] := by
    have h : 0*4 ≤ 31 ∧ 0*2 ≤ 42 ∧ 0*slack (4,2) ≤ 0 ∧ 0*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 31 42 0 0).map (0::·) = []
    rw [sub129]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 1 = [unpack 22 21474848769] := by
    have h : 1*4 ≤ 31 ∧ 1*2 ≤ 42 ∧ 1*slack (4,2) ≤ 0 ∧ 1*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 27 40 0 0).map (1::·) = [unpack 22 21474848769]
    rw [sub130]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*2 ≤ 42 ∧ 2*slack (4,2) ≤ 0 ∧ 2*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 23 38 0 0).map (2::·) = []
    rw [sub131]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*2 ≤ 42 ∧ 3*slack (4,2) ≤ 0 ∧ 3*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 19 36 0 0).map (3::·) = []
    rw [sub132]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 4 = [] := by
    have h : 4*4 ≤ 31 ∧ 4*2 ≤ 42 ∧ 4*slack (4,2) ≤ 0 ∧ 4*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 15 34 0 0).map (4::·) = []
    rw [sub133]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*2 ≤ 42 ∧ 5*slack (4,2) ≤ 0 ∧ 5*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 11 32 0 0).map (5::·) = []
    rw [sub134]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*2 ≤ 42 ∧ 6*slack (4,2) ≤ 0 ∧ 6*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 7 30 0 0).map (6::·) = []
    rw [sub135]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*2 ≤ 42 ∧ 7*slack (4,2) ≤ 0 ∧ 7*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 3 28 0 0).map (7::·) = []
    rw [sub136]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*2 ≤ 42 ∧ 8*slack (4,2) ≤ 0 ∧ 8*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*2 ≤ 42 ∧ 9*slack (4,2) ≤ 0 ∧ 9*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 9 31 42 0 0 = [unpack 22 21474848769]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 9 31 42 0 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 9 31 42 0 0) = [unpack 22 21474848769]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub138 : enumerate (coreTypes.drop 1) 13 51 58 4 4 = [unpack 23 1708288, unpack 23 1769488, unpack 23 68720067088, unpack 23 4295622688, unpack 23 68720070688, unpack 23 1099512217888, unpack 23 68721115393, unpack 23 68736843793, unpack 23 1099513266193, unpack 23 137439477793, unpack 23 1168231567393, unpack 23 137440464898, unpack 23 2199024762898, unpack 23 206158823698, unpack 23 1236950974498, unpack 23 206159872003, unpack 23 343597580308] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 0 = [unpack 23 1708288, unpack 23 1769488, unpack 23 68720067088, unpack 23 4295622688, unpack 23 68720070688, unpack 23 1099512217888] := by
    have h : 0*5 ≤ 51 ∧ 0*4 ≤ 58 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 13 51 58 4 4).map (0::·) = [unpack 23 1708288, unpack 23 1769488, unpack 23 68720067088, unpack 23 4295622688, unpack 23 68720070688, unpack 23 1099512217888]
    rw [sub86]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 1 = [unpack 23 68721115393, unpack 23 68736843793, unpack 23 1099513266193, unpack 23 137439477793, unpack 23 1168231567393] := by
    have h : 1*5 ≤ 51 ∧ 1*4 ≤ 58 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 12 46 54 3 3).map (1::·) = [unpack 23 68721115393, unpack 23 68736843793, unpack 23 1099513266193, unpack 23 137439477793, unpack 23 1168231567393]
    rw [sub101]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 2 = [unpack 23 137440464898, unpack 23 2199024762898, unpack 23 206158823698, unpack 23 1236950974498] := by
    have h : 2*5 ≤ 51 ∧ 2*4 ≤ 58 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 11 41 50 2 2).map (2::·) = [unpack 23 137440464898, unpack 23 2199024762898, unpack 23 206158823698, unpack 23 1236950974498]
    rw [sub117]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 3 = [unpack 23 206159872003] := by
    have h : 3*5 ≤ 51 ∧ 3*4 ≤ 58 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 10 36 46 1 1).map (3::·) = [unpack 23 206159872003]
    rw [sub128]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 4 = [unpack 23 343597580308] := by
    have h : 4*5 ≤ 51 ∧ 4*4 ≤ 58 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 4 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 9 31 42 0 0).map (4::·) = [unpack 23 343597580308]
    rw [sub137]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 5 = [] := by
    have h : ¬ (5*5 ≤ 51 ∧ 5*4 ≤ 58 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 6 = [] := by
    have h : ¬ (6*5 ≤ 51 ∧ 6*4 ≤ 58 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 7 = [] := by
    have h : ¬ (7*5 ≤ 51 ∧ 7*4 ≤ 58 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 8 = [] := by
    have h : ¬ (8*5 ≤ 51 ∧ 8*4 ≤ 58 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 9 = [] := by
    have h : ¬ (9*5 ≤ 51 ∧ 9*4 ≤ 58 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 10 = [] := by
    have h : ¬ (10*5 ≤ 51 ∧ 10*4 ≤ 58 ∧ 10*slack (5,4) ≤ 4 ∧ 10*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 11 = [] := by
    have h : ¬ (11*5 ≤ 51 ∧ 11*4 ≤ 58 ∧ 11*slack (5,4) ≤ 4 ∧ 11*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 12 = [] := by
    have h : ¬ (12*5 ≤ 51 ∧ 12*4 ≤ 58 ∧ 12*slack (5,4) ≤ 4 ∧ 12*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  have row13 : enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4 13 = [] := by
    have h : ¬ (13*5 ≤ 51 ∧ 13*4 ≤ 58 ∧ 13*slack (5,4) ≤ 4 ∧ 13*five (5,4) ≤ 4) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 13 51 58 4 4 = [unpack 23 1708288, unpack 23 1769488, unpack 23 68720067088, unpack 23 4295622688, unpack 23 68720070688, unpack 23 1099512217888, unpack 23 68721115393, unpack 23 68736843793, unpack 23 1099513266193, unpack 23 137439477793, unpack 23 1168231567393, unpack 23 137440464898, unpack 23 2199024762898, unpack 23 206158823698, unpack 23 1236950974498, unpack 23 206159872003, unpack 23 343597580308]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 13 51 58 4 4 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 13 51 58 4 4) = [unpack 23 1708288, unpack 23 1769488, unpack 23 68720067088, unpack 23 4295622688, unpack 23 68720070688, unpack 23 1099512217888, unpack 23 68721115393, unpack 23 68736843793, unpack 23 1099513266193, unpack 23 137439477793, unpack 23 1168231567393, unpack 23 137440464898, unpack 23 2199024762898, unpack 23 206158823698, unpack 23 1236950974498, unpack 23 206159872003, unpack 23 343597580308]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13]
  first | rfl | decide +kernel

theorem sub139 : enumerate (coreTypes.drop 5) 12 46 55 4 3 = [unpack 19 65562] := by decide +kernel

theorem sub140 : enumerate (coreTypes.drop 5) 11 42 51 2 3 = [unpack 19 1048601] := by decide +kernel

theorem sub141 : enumerate (coreTypes.drop 5) 10 38 47 0 3 = [] := by decide +kernel


end N5Reduction.Core28Histograms.Enum61
