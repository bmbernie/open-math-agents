import IndependentCore28Enum61Part02
 
namespace N5Reduction.Core28Histograms.Enum61
 
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
 
theorem sub188 : enumerate (coreTypes.drop 3) 10 36 47 2 1 = [unpack 21 4831843840] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 0 = [unpack 21 4831843840] := by
    have h : 0*4 ≤ 36 ∧ 0*3 ≤ 47 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 36 47 2 1).map (0::·) = [unpack 21 4831843840]
    rw [sub186]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 1 = [] := by
    have h : 1*4 ≤ 36 ∧ 1*3 ≤ 47 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 44 0 1).map (1::·) = []
    rw [sub187]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 2 = [] := by
    have h : ¬ (2*4 ≤ 36 ∧ 2*3 ≤ 47 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 3 = [] := by
    have h : ¬ (3*4 ≤ 36 ∧ 3*3 ≤ 47 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 4 = [] := by
    have h : ¬ (4*4 ≤ 36 ∧ 4*3 ≤ 47 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 5 = [] := by
    have h : ¬ (5*4 ≤ 36 ∧ 5*3 ≤ 47 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 6 = [] := by
    have h : ¬ (6*4 ≤ 36 ∧ 6*3 ≤ 47 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 7 = [] := by
    have h : ¬ (7*4 ≤ 36 ∧ 7*3 ≤ 47 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 8 = [] := by
    have h : ¬ (8*4 ≤ 36 ∧ 8*3 ≤ 47 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 9 = [] := by
    have h : ¬ (9*4 ≤ 36 ∧ 9*3 ≤ 47 ∧ 9*slack (4,3) ≤ 2 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*3 ≤ 47 ∧ 10*slack (4,3) ≤ 2 ∧ 10*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 36 47 2 1 = [unpack 21 4831843840]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 36 47 2 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 36 47 2 1) = [unpack 21 4831843840]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub189 : enumerate (coreTypes.drop 4) 9 32 45 2 1 = [unpack 20 67108944] := by decide +kernel

theorem sub190 : enumerate (coreTypes.drop 4) 8 28 42 0 1 = [] := by decide +kernel

theorem sub191 : enumerate (coreTypes.drop 3) 9 32 45 2 1 = [unpack 21 1073743104] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 0 = [unpack 21 1073743104] := by
    have h : 0*4 ≤ 32 ∧ 0*3 ≤ 45 ∧ 0*slack (4,3) ≤ 2 ∧ 0*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 32 45 2 1).map (0::·) = [unpack 21 1073743104]
    rw [sub189]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 1 = [] := by
    have h : 1*4 ≤ 32 ∧ 1*3 ≤ 45 ∧ 1*slack (4,3) ≤ 2 ∧ 1*five (4,3) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 28 42 0 1).map (1::·) = []
    rw [sub190]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 2 = [] := by
    have h : ¬ (2*4 ≤ 32 ∧ 2*3 ≤ 45 ∧ 2*slack (4,3) ≤ 2 ∧ 2*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 3 = [] := by
    have h : ¬ (3*4 ≤ 32 ∧ 3*3 ≤ 45 ∧ 3*slack (4,3) ≤ 2 ∧ 3*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 4 = [] := by
    have h : ¬ (4*4 ≤ 32 ∧ 4*3 ≤ 45 ∧ 4*slack (4,3) ≤ 2 ∧ 4*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 5 = [] := by
    have h : ¬ (5*4 ≤ 32 ∧ 5*3 ≤ 45 ∧ 5*slack (4,3) ≤ 2 ∧ 5*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 6 = [] := by
    have h : ¬ (6*4 ≤ 32 ∧ 6*3 ≤ 45 ∧ 6*slack (4,3) ≤ 2 ∧ 6*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 7 = [] := by
    have h : ¬ (7*4 ≤ 32 ∧ 7*3 ≤ 45 ∧ 7*slack (4,3) ≤ 2 ∧ 7*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 8 = [] := by
    have h : ¬ (8*4 ≤ 32 ∧ 8*3 ≤ 45 ∧ 8*slack (4,3) ≤ 2 ∧ 8*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1 9 = [] := by
    have h : ¬ (9*4 ≤ 32 ∧ 9*3 ≤ 45 ∧ 9*slack (4,3) ≤ 2 ∧ 9*five (4,3) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 9 32 45 2 1 = [unpack 21 1073743104]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 9 32 45 2 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 9 32 45 2 1) = [unpack 21 1073743104]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub192 : enumerate (coreTypes.drop 3) 8 28 43 2 1 = [] := by decide +kernel

theorem sub193 : enumerate (coreTypes.drop 3) 7 24 41 2 1 = [] := by decide +kernel

theorem sub194 : enumerate (coreTypes.drop 3) 6 20 39 2 1 = [] := by decide +kernel

theorem sub195 : enumerate (coreTypes.drop 3) 5 16 37 2 1 = [] := by decide +kernel

theorem sub196 : enumerate (coreTypes.drop 3) 4 12 35 2 1 = [] := by decide +kernel

theorem sub197 : enumerate (coreTypes.drop 3) 3 8 33 2 1 = [] := by decide +kernel

theorem sub198 : enumerate (coreTypes.drop 3) 2 4 31 2 1 = [] := by decide +kernel

theorem sub199 : enumerate (coreTypes.drop 3) 1 0 29 2 1 = [] := by decide +kernel

theorem sub200 : enumerate (coreTypes.drop 2) 10 36 47 2 1 = [unpack 22 77309501440, unpack 22 17179889665] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 0 = [unpack 22 77309501440] := by
    have h : 0*4 ≤ 36 ∧ 0*2 ≤ 47 ∧ 0*slack (4,2) ≤ 2 ∧ 0*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 36 47 2 1).map (0::·) = [unpack 22 77309501440]
    rw [sub188]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 1 = [unpack 22 17179889665] := by
    have h : 1*4 ≤ 36 ∧ 1*2 ≤ 47 ∧ 1*slack (4,2) ≤ 2 ∧ 1*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 32 45 2 1).map (1::·) = [unpack 22 17179889665]
    rw [sub191]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 2 = [] := by
    have h : 2*4 ≤ 36 ∧ 2*2 ≤ 47 ∧ 2*slack (4,2) ≤ 2 ∧ 2*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 28 43 2 1).map (2::·) = []
    rw [sub192]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 3 = [] := by
    have h : 3*4 ≤ 36 ∧ 3*2 ≤ 47 ∧ 3*slack (4,2) ≤ 2 ∧ 3*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 24 41 2 1).map (3::·) = []
    rw [sub193]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 4 = [] := by
    have h : 4*4 ≤ 36 ∧ 4*2 ≤ 47 ∧ 4*slack (4,2) ≤ 2 ∧ 4*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 20 39 2 1).map (4::·) = []
    rw [sub194]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 5 = [] := by
    have h : 5*4 ≤ 36 ∧ 5*2 ≤ 47 ∧ 5*slack (4,2) ≤ 2 ∧ 5*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 16 37 2 1).map (5::·) = []
    rw [sub195]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 6 = [] := by
    have h : 6*4 ≤ 36 ∧ 6*2 ≤ 47 ∧ 6*slack (4,2) ≤ 2 ∧ 6*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 12 35 2 1).map (6::·) = []
    rw [sub196]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 7 = [] := by
    have h : 7*4 ≤ 36 ∧ 7*2 ≤ 47 ∧ 7*slack (4,2) ≤ 2 ∧ 7*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 8 33 2 1).map (7::·) = []
    rw [sub197]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 8 = [] := by
    have h : 8*4 ≤ 36 ∧ 8*2 ≤ 47 ∧ 8*slack (4,2) ≤ 2 ∧ 8*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 4 31 2 1).map (8::·) = []
    rw [sub198]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 9 = [] := by
    have h : 9*4 ≤ 36 ∧ 9*2 ≤ 47 ∧ 9*slack (4,2) ≤ 2 ∧ 9*five (4,2) ≤ 1 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 0 29 2 1).map (9::·) = []
    rw [sub199]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1 10 = [] := by
    have h : ¬ (10*4 ≤ 36 ∧ 10*2 ≤ 47 ∧ 10*slack (4,2) ≤ 2 ∧ 10*five (4,2) ≤ 1) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 10 36 47 2 1 = [unpack 22 77309501440, unpack 22 17179889665]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 10 36 47 2 1 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 10 36 47 2 1) = [unpack 22 77309501440, unpack 22 17179889665]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub201 : enumerate (coreTypes.drop 3) 9 31 43 1 0 = [] := by decide +kernel

theorem sub202 : enumerate (coreTypes.drop 3) 8 27 41 1 0 = [unpack 21 5368709888] := by decide +kernel

theorem sub203 : enumerate (coreTypes.drop 3) 7 23 39 1 0 = [] := by decide +kernel

theorem sub204 : enumerate (coreTypes.drop 3) 6 19 37 1 0 = [] := by decide +kernel

theorem sub205 : enumerate (coreTypes.drop 3) 5 15 35 1 0 = [] := by decide +kernel

theorem sub206 : enumerate (coreTypes.drop 3) 4 11 33 1 0 = [] := by decide +kernel

theorem sub207 : enumerate (coreTypes.drop 3) 3 7 31 1 0 = [] := by decide +kernel

theorem sub208 : enumerate (coreTypes.drop 3) 2 3 29 1 0 = [] := by decide +kernel

theorem sub209 : enumerate (coreTypes.drop 2) 9 31 43 1 0 = [unpack 22 85899358209] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 0 = [] := by
    have h : 0*4 ≤ 31 ∧ 0*2 ≤ 43 ∧ 0*slack (4,2) ≤ 1 ∧ 0*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 31 43 1 0).map (0::·) = []
    rw [sub201]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 1 = [unpack 22 85899358209] := by
    have h : 1*4 ≤ 31 ∧ 1*2 ≤ 43 ∧ 1*slack (4,2) ≤ 1 ∧ 1*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 27 41 1 0).map (1::·) = [unpack 22 85899358209]
    rw [sub202]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 2 = [] := by
    have h : 2*4 ≤ 31 ∧ 2*2 ≤ 43 ∧ 2*slack (4,2) ≤ 1 ∧ 2*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 23 39 1 0).map (2::·) = []
    rw [sub203]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 3 = [] := by
    have h : 3*4 ≤ 31 ∧ 3*2 ≤ 43 ∧ 3*slack (4,2) ≤ 1 ∧ 3*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 19 37 1 0).map (3::·) = []
    rw [sub204]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 4 = [] := by
    have h : 4*4 ≤ 31 ∧ 4*2 ≤ 43 ∧ 4*slack (4,2) ≤ 1 ∧ 4*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 15 35 1 0).map (4::·) = []
    rw [sub205]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 5 = [] := by
    have h : 5*4 ≤ 31 ∧ 5*2 ≤ 43 ∧ 5*slack (4,2) ≤ 1 ∧ 5*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 11 33 1 0).map (5::·) = []
    rw [sub206]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 6 = [] := by
    have h : 6*4 ≤ 31 ∧ 6*2 ≤ 43 ∧ 6*slack (4,2) ≤ 1 ∧ 6*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 7 31 1 0).map (6::·) = []
    rw [sub207]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 7 = [] := by
    have h : 7*4 ≤ 31 ∧ 7*2 ≤ 43 ∧ 7*slack (4,2) ≤ 1 ∧ 7*five (4,2) ≤ 0 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 3 29 1 0).map (7::·) = []
    rw [sub208]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 8 = [] := by
    have h : ¬ (8*4 ≤ 31 ∧ 8*2 ≤ 43 ∧ 8*slack (4,2) ≤ 1 ∧ 8*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0 9 = [] := by
    have h : ¬ (9*4 ≤ 31 ∧ 9*2 ≤ 43 ∧ 9*slack (4,2) ≤ 1 ∧ 9*five (4,2) ≤ 0) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 9 31 43 1 0 = [unpack 22 85899358209]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 9 31 43 1 0 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 9 31 43 1 0) = [unpack 22 85899358209]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9]
  first | rfl | decide +kernel

theorem sub210 : enumerate (coreTypes.drop 1) 12 46 55 4 3 = [unpack 23 4296671232, unpack 23 68721119232, unpack 23 1099513266432, unpack 23 68988502032, unpack 23 1099528994832, unpack 23 137439420432, unpack 23 137439478032, unpack 23 1168231628832, unpack 23 2199023718432, unpack 23 137440526337, unpack 23 1168232615937, unpack 23 141734379537, unpack 23 206158827537, unpack 23 1236950974737, unpack 23 2267743125537, unpack 23 1236952023042, unpack 23 274878234642, unpack 23 1374389731347] := by
  have row0 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 0 = [unpack 23 4296671232, unpack 23 68721119232, unpack 23 1099513266432, unpack 23 68988502032, unpack 23 1099528994832, unpack 23 137439420432, unpack 23 137439478032, unpack 23 1168231628832, unpack 23 2199023718432] := by
    have h : 0*5 ≤ 46 ∧ 0*4 ≤ 55 ∧ 0*slack (5,4) ≤ 4 ∧ 0*five (5,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 12 46 55 4 3).map (0::·) = [unpack 23 4296671232, unpack 23 68721119232, unpack 23 1099513266432, unpack 23 68988502032, unpack 23 1099528994832, unpack 23 137439420432, unpack 23 137439478032, unpack 23 1168231628832, unpack 23 2199023718432]
    rw [sub163]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 1 = [unpack 23 137440526337, unpack 23 1168232615937, unpack 23 141734379537, unpack 23 206158827537, unpack 23 1236950974737, unpack 23 2267743125537] := by
    have h : 1*5 ≤ 46 ∧ 1*4 ≤ 55 ∧ 1*slack (5,4) ≤ 4 ∧ 1*five (5,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 11 41 51 3 2).map (1::·) = [unpack 23 137440526337, unpack 23 1168232615937, unpack 23 141734379537, unpack 23 206158827537, unpack 23 1236950974737, unpack 23 2267743125537]
    rw [sub183]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 2 = [unpack 23 1236952023042, unpack 23 274878234642] := by
    have h : 2*5 ≤ 46 ∧ 2*4 ≤ 55 ∧ 2*slack (5,4) ≤ 4 ∧ 2*five (5,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 10 36 47 2 1).map (2::·) = [unpack 23 1236952023042, unpack 23 274878234642]
    rw [sub200]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 3 = [unpack 23 1374389731347] := by
    have h : 3*5 ≤ 46 ∧ 3*4 ≤ 55 ∧ 3*slack (5,4) ≤ 4 ∧ 3*five (5,4) ≤ 3 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 2) 9 31 43 1 0).map (3::·) = [unpack 23 1374389731347]
    rw [sub209]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 4 = [] := by
    have h : ¬ (4*5 ≤ 46 ∧ 4*4 ≤ 55 ∧ 4*slack (5,4) ≤ 4 ∧ 4*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 5 = [] := by
    have h : ¬ (5*5 ≤ 46 ∧ 5*4 ≤ 55 ∧ 5*slack (5,4) ≤ 4 ∧ 5*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 6 = [] := by
    have h : ¬ (6*5 ≤ 46 ∧ 6*4 ≤ 55 ∧ 6*slack (5,4) ≤ 4 ∧ 6*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 7 = [] := by
    have h : ¬ (7*5 ≤ 46 ∧ 7*4 ≤ 55 ∧ 7*slack (5,4) ≤ 4 ∧ 7*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 8 = [] := by
    have h : ¬ (8*5 ≤ 46 ∧ 8*4 ≤ 55 ∧ 8*slack (5,4) ≤ 4 ∧ 8*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 9 = [] := by
    have h : ¬ (9*5 ≤ 46 ∧ 9*4 ≤ 55 ∧ 9*slack (5,4) ≤ 4 ∧ 9*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 10 = [] := by
    have h : ¬ (10*5 ≤ 46 ∧ 10*4 ≤ 55 ∧ 10*slack (5,4) ≤ 4 ∧ 10*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 11 = [] := by
    have h : ¬ (11*5 ≤ 46 ∧ 11*4 ≤ 55 ∧ 11*slack (5,4) ≤ 4 ∧ 11*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  have row12 : enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3 12 = [] := by
    have h : ¬ (12*5 ≤ 46 ∧ 12*4 ≤ 55 ∧ 12*slack (5,4) ≤ 4 ∧ 12*five (5,4) ≤ 3) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((5,4)::coreTypes.drop 2) 12 46 55 4 3 = [unpack 23 4296671232, unpack 23 68721119232, unpack 23 1099513266432, unpack 23 68988502032, unpack 23 1099528994832, unpack 23 137439420432, unpack 23 137439478032, unpack 23 1168231628832, unpack 23 2199023718432, unpack 23 137440526337, unpack 23 1168232615937, unpack 23 141734379537, unpack 23 206158827537, unpack 23 1236950974737, unpack 23 2267743125537, unpack 23 1236952023042, unpack 23 274878234642, unpack 23 1374389731347]
  rw [enumerate_step (5,4) (coreTypes.drop 2) 12 46 55 4 3 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].flatMap (enumerateBranch (5,4) (coreTypes.drop 2) 12 46 55 4 3) = [unpack 23 4296671232, unpack 23 68721119232, unpack 23 1099513266432, unpack 23 68988502032, unpack 23 1099528994832, unpack 23 137439420432, unpack 23 137439478032, unpack 23 1168231628832, unpack 23 2199023718432, unpack 23 137440526337, unpack 23 1168232615937, unpack 23 141734379537, unpack 23 206158827537, unpack 23 1236950974737, unpack 23 2267743125537, unpack 23 1236952023042, unpack 23 274878234642, unpack 23 1374389731347]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12]
  first | rfl | decide +kernel

theorem sub211 : enumerate (coreTypes.drop 5) 11 41 52 4 2 = [unpack 19 2097416, unpack 19 17825816] := by decide +kernel

theorem sub212 : enumerate (coreTypes.drop 5) 10 37 48 2 2 = [unpack 19 33554455] := by decide +kernel

theorem sub213 : enumerate (coreTypes.drop 5) 9 33 44 0 2 = [] := by decide +kernel

theorem sub214 : enumerate (coreTypes.drop 4) 11 41 52 4 2 = [unpack 20 33558656, unpack 20 285213056, unpack 20 536871281] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 0 = [unpack 20 33558656, unpack 20 285213056] := by
    have h : 0*4 ≤ 41 ∧ 0*4 ≤ 52 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 11 41 52 4 2).map (0::·) = [unpack 20 33558656, unpack 20 285213056]
    rw [sub211]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 1 = [unpack 20 536871281] := by
    have h : 1*4 ≤ 41 ∧ 1*4 ≤ 52 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 37 48 2 2).map (1::·) = [unpack 20 536871281]
    rw [sub212]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 2 = [] := by
    have h : 2*4 ≤ 41 ∧ 2*4 ≤ 52 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 33 44 0 2).map (2::·) = []
    rw [sub213]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 3 = [] := by
    have h : ¬ (3*4 ≤ 41 ∧ 3*4 ≤ 52 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 4 = [] := by
    have h : ¬ (4*4 ≤ 41 ∧ 4*4 ≤ 52 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 5 = [] := by
    have h : ¬ (5*4 ≤ 41 ∧ 5*4 ≤ 52 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 6 = [] := by
    have h : ¬ (6*4 ≤ 41 ∧ 6*4 ≤ 52 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 7 = [] := by
    have h : ¬ (7*4 ≤ 41 ∧ 7*4 ≤ 52 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 8 = [] := by
    have h : ¬ (8*4 ≤ 41 ∧ 8*4 ≤ 52 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 9 = [] := by
    have h : ¬ (9*4 ≤ 41 ∧ 9*4 ≤ 52 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 10 = [] := by
    have h : ¬ (10*4 ≤ 41 ∧ 10*4 ≤ 52 ∧ 10*slack (4,4) ≤ 4 ∧ 10*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*4 ≤ 52 ∧ 11*slack (4,4) ≤ 4 ∧ 11*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 11 41 52 4 2 = [unpack 20 33558656, unpack 20 285213056, unpack 20 536871281]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 11 41 52 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 11 41 52 4 2) = [unpack 20 33558656, unpack 20 285213056, unpack 20 536871281]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub215 : enumerate (coreTypes.drop 4) 10 37 49 2 2 = [unpack 20 50331745] := by decide +kernel

theorem sub216 : enumerate (coreTypes.drop 4) 9 33 46 0 2 = [] := by decide +kernel

theorem sub217 : enumerate (coreTypes.drop 3) 11 41 52 4 2 = [unpack 21 536938496, unpack 21 4563408896, unpack 21 8589940496, unpack 21 805307921] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 0 = [unpack 21 536938496, unpack 21 4563408896, unpack 21 8589940496] := by
    have h : 0*4 ≤ 41 ∧ 0*3 ≤ 52 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 11 41 52 4 2).map (0::·) = [unpack 21 536938496, unpack 21 4563408896, unpack 21 8589940496]
    rw [sub214]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 1 = [unpack 21 805307921] := by
    have h : 1*4 ≤ 41 ∧ 1*3 ≤ 52 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 49 2 2).map (1::·) = [unpack 21 805307921]
    rw [sub215]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 2 = [] := by
    have h : 2*4 ≤ 41 ∧ 2*3 ≤ 52 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 33 46 0 2).map (2::·) = []
    rw [sub216]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 3 = [] := by
    have h : ¬ (3*4 ≤ 41 ∧ 3*3 ≤ 52 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 4 = [] := by
    have h : ¬ (4*4 ≤ 41 ∧ 4*3 ≤ 52 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 5 = [] := by
    have h : ¬ (5*4 ≤ 41 ∧ 5*3 ≤ 52 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 6 = [] := by
    have h : ¬ (6*4 ≤ 41 ∧ 6*3 ≤ 52 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 7 = [] := by
    have h : ¬ (7*4 ≤ 41 ∧ 7*3 ≤ 52 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 8 = [] := by
    have h : ¬ (8*4 ≤ 41 ∧ 8*3 ≤ 52 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 9 = [] := by
    have h : ¬ (9*4 ≤ 41 ∧ 9*3 ≤ 52 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 10 = [] := by
    have h : ¬ (10*4 ≤ 41 ∧ 10*3 ≤ 52 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row11 : enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*3 ≤ 52 ∧ 11*slack (4,3) ≤ 4 ∧ 11*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 11 41 52 4 2 = [unpack 21 536938496, unpack 21 4563408896, unpack 21 8589940496, unpack 21 805307921]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 11 41 52 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 11 41 52 4 2) = [unpack 21 536938496, unpack 21 4563408896, unpack 21 8589940496, unpack 21 805307921]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub218 : enumerate (coreTypes.drop 5) 10 37 50 4 2 = [unpack 19 3145735, unpack 19 17891335] := by decide +kernel

theorem sub219 : enumerate (coreTypes.drop 5) 9 33 46 2 2 = [unpack 19 18874374] := by decide +kernel

theorem sub220 : enumerate (coreTypes.drop 5) 8 29 42 0 2 = [] := by decide +kernel

theorem sub221 : enumerate (coreTypes.drop 4) 10 37 50 4 2 = [unpack 20 50331760, unpack 20 286261360, unpack 20 301989985] := by
  have row0 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 0 = [unpack 20 50331760, unpack 20 286261360] := by
    have h : 0*4 ≤ 37 ∧ 0*4 ≤ 50 ∧ 0*slack (4,4) ≤ 4 ∧ 0*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 10 37 50 4 2).map (0::·) = [unpack 20 50331760, unpack 20 286261360]
    rw [sub218]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 1 = [unpack 20 301989985] := by
    have h : 1*4 ≤ 37 ∧ 1*4 ≤ 50 ∧ 1*slack (4,4) ≤ 4 ∧ 1*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 9 33 46 2 2).map (1::·) = [unpack 20 301989985]
    rw [sub219]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 2 = [] := by
    have h : 2*4 ≤ 37 ∧ 2*4 ≤ 50 ∧ 2*slack (4,4) ≤ 4 ∧ 2*five (4,4) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 5) 8 29 42 0 2).map (2::·) = []
    rw [sub220]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 3 = [] := by
    have h : ¬ (3*4 ≤ 37 ∧ 3*4 ≤ 50 ∧ 3*slack (4,4) ≤ 4 ∧ 3*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 4 = [] := by
    have h : ¬ (4*4 ≤ 37 ∧ 4*4 ≤ 50 ∧ 4*slack (4,4) ≤ 4 ∧ 4*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 5 = [] := by
    have h : ¬ (5*4 ≤ 37 ∧ 5*4 ≤ 50 ∧ 5*slack (4,4) ≤ 4 ∧ 5*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 6 = [] := by
    have h : ¬ (6*4 ≤ 37 ∧ 6*4 ≤ 50 ∧ 6*slack (4,4) ≤ 4 ∧ 6*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 7 = [] := by
    have h : ¬ (7*4 ≤ 37 ∧ 7*4 ≤ 50 ∧ 7*slack (4,4) ≤ 4 ∧ 7*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 8 = [] := by
    have h : ¬ (8*4 ≤ 37 ∧ 8*4 ≤ 50 ∧ 8*slack (4,4) ≤ 4 ∧ 8*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 9 = [] := by
    have h : ¬ (9*4 ≤ 37 ∧ 9*4 ≤ 50 ∧ 9*slack (4,4) ≤ 4 ∧ 9*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2 10 = [] := by
    have h : ¬ (10*4 ≤ 37 ∧ 10*4 ≤ 50 ∧ 10*slack (4,4) ≤ 4 ∧ 10*five (4,4) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,4)::coreTypes.drop 5) 10 37 50 4 2 = [unpack 20 50331760, unpack 20 286261360, unpack 20 301989985]
  rw [enumerate_step (4,4) (coreTypes.drop 5) 10 37 50 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,4) (coreTypes.drop 5) 10 37 50 4 2) = [unpack 20 50331760, unpack 20 286261360, unpack 20 301989985]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub222 : enumerate (coreTypes.drop 4) 9 33 47 2 2 = [unpack 20 553648224] := by decide +kernel

theorem sub223 : enumerate (coreTypes.drop 4) 8 29 44 0 2 = [] := by decide +kernel

theorem sub224 : enumerate (coreTypes.drop 3) 10 37 50 4 2 = [unpack 21 805308160, unpack 21 4580181760, unpack 21 4831839760, unpack 21 8858371585] := by
  have row0 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 0 = [unpack 21 805308160, unpack 21 4580181760, unpack 21 4831839760] := by
    have h : 0*4 ≤ 37 ∧ 0*3 ≤ 50 ∧ 0*slack (4,3) ≤ 4 ∧ 0*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 10 37 50 4 2).map (0::·) = [unpack 21 805308160, unpack 21 4580181760, unpack 21 4831839760]
    rw [sub221]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 1 = [unpack 21 8858371585] := by
    have h : 1*4 ≤ 37 ∧ 1*3 ≤ 50 ∧ 1*slack (4,3) ≤ 4 ∧ 1*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 9 33 47 2 2).map (1::·) = [unpack 21 8858371585]
    rw [sub222]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 2 = [] := by
    have h : 2*4 ≤ 37 ∧ 2*3 ≤ 50 ∧ 2*slack (4,3) ≤ 4 ∧ 2*five (4,3) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 4) 8 29 44 0 2).map (2::·) = []
    rw [sub223]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 3 = [] := by
    have h : ¬ (3*4 ≤ 37 ∧ 3*3 ≤ 50 ∧ 3*slack (4,3) ≤ 4 ∧ 3*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row4 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 4 = [] := by
    have h : ¬ (4*4 ≤ 37 ∧ 4*3 ≤ 50 ∧ 4*slack (4,3) ≤ 4 ∧ 4*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row5 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 5 = [] := by
    have h : ¬ (5*4 ≤ 37 ∧ 5*3 ≤ 50 ∧ 5*slack (4,3) ≤ 4 ∧ 5*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row6 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 6 = [] := by
    have h : ¬ (6*4 ≤ 37 ∧ 6*3 ≤ 50 ∧ 6*slack (4,3) ≤ 4 ∧ 6*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row7 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 7 = [] := by
    have h : ¬ (7*4 ≤ 37 ∧ 7*3 ≤ 50 ∧ 7*slack (4,3) ≤ 4 ∧ 7*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row8 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 8 = [] := by
    have h : ¬ (8*4 ≤ 37 ∧ 8*3 ≤ 50 ∧ 8*slack (4,3) ≤ 4 ∧ 8*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row9 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 9 = [] := by
    have h : ¬ (9*4 ≤ 37 ∧ 9*3 ≤ 50 ∧ 9*slack (4,3) ≤ 4 ∧ 9*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  have row10 : enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2 10 = [] := by
    have h : ¬ (10*4 ≤ 37 ∧ 10*3 ≤ 50 ∧ 10*slack (4,3) ≤ 4 ∧ 10*five (4,3) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,3)::coreTypes.drop 4) 10 37 50 4 2 = [unpack 21 805308160, unpack 21 4580181760, unpack 21 4831839760, unpack 21 8858371585]
  rw [enumerate_step (4,3) (coreTypes.drop 4) 10 37 50 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10].flatMap (enumerateBranch (4,3) (coreTypes.drop 4) 10 37 50 4 2) = [unpack 21 805308160, unpack 21 4580181760, unpack 21 4831839760, unpack 21 8858371585]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10]
  first | rfl | decide +kernel

theorem sub225 : enumerate (coreTypes.drop 3) 9 33 48 4 2 = [unpack 21 12884903424] := by decide +kernel

theorem sub226 : enumerate (coreTypes.drop 3) 8 29 46 4 2 = [] := by decide +kernel

theorem sub227 : enumerate (coreTypes.drop 3) 7 25 44 4 2 = [] := by decide +kernel

theorem sub228 : enumerate (coreTypes.drop 3) 6 21 42 4 2 = [] := by decide +kernel

theorem sub229 : enumerate (coreTypes.drop 3) 5 17 40 4 2 = [] := by decide +kernel

theorem sub230 : enumerate (coreTypes.drop 3) 4 13 38 4 2 = [] := by decide +kernel

theorem sub231 : enumerate (coreTypes.drop 3) 3 9 36 4 2 = [] := by decide +kernel

theorem sub232 : enumerate (coreTypes.drop 3) 2 5 34 4 2 = [] := by decide +kernel

theorem sub233 : enumerate (coreTypes.drop 3) 1 1 32 4 2 = [] := by decide +kernel

theorem sub234 : enumerate (coreTypes.drop 2) 11 41 52 4 2 = [unpack 22 8591015936, unpack 22 73014542336, unpack 22 137439047936, unpack 22 12884926736, unpack 22 12884930561, unpack 22 73282908161, unpack 22 77309436161, unpack 22 141733945361, unpack 22 206158454786] := by
  have row0 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 0 = [unpack 22 8591015936, unpack 22 73014542336, unpack 22 137439047936, unpack 22 12884926736] := by
    have h : 0*4 ≤ 41 ∧ 0*2 ≤ 52 ∧ 0*slack (4,2) ≤ 4 ∧ 0*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 11 41 52 4 2).map (0::·) = [unpack 22 8591015936, unpack 22 73014542336, unpack 22 137439047936, unpack 22 12884926736]
    rw [sub217]
    first | rfl | decide +kernel
  have row1 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 1 = [unpack 22 12884930561, unpack 22 73282908161, unpack 22 77309436161, unpack 22 141733945361] := by
    have h : 1*4 ≤ 41 ∧ 1*2 ≤ 52 ∧ 1*slack (4,2) ≤ 4 ∧ 1*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 10 37 50 4 2).map (1::·) = [unpack 22 12884930561, unpack 22 73282908161, unpack 22 77309436161, unpack 22 141733945361]
    rw [sub224]
    first | rfl | decide +kernel
  have row2 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 2 = [unpack 22 206158454786] := by
    have h : 2*4 ≤ 41 ∧ 2*2 ≤ 52 ∧ 2*slack (4,2) ≤ 4 ∧ 2*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 9 33 48 4 2).map (2::·) = [unpack 22 206158454786]
    rw [sub225]
    first | rfl | decide +kernel
  have row3 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 3 = [] := by
    have h : 3*4 ≤ 41 ∧ 3*2 ≤ 52 ∧ 3*slack (4,2) ≤ 4 ∧ 3*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 8 29 46 4 2).map (3::·) = []
    rw [sub226]
    first | rfl | decide +kernel
  have row4 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 4 = [] := by
    have h : 4*4 ≤ 41 ∧ 4*2 ≤ 52 ∧ 4*slack (4,2) ≤ 4 ∧ 4*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 7 25 44 4 2).map (4::·) = []
    rw [sub227]
    first | rfl | decide +kernel
  have row5 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 5 = [] := by
    have h : 5*4 ≤ 41 ∧ 5*2 ≤ 52 ∧ 5*slack (4,2) ≤ 4 ∧ 5*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 6 21 42 4 2).map (5::·) = []
    rw [sub228]
    first | rfl | decide +kernel
  have row6 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 6 = [] := by
    have h : 6*4 ≤ 41 ∧ 6*2 ≤ 52 ∧ 6*slack (4,2) ≤ 4 ∧ 6*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 5 17 40 4 2).map (6::·) = []
    rw [sub229]
    first | rfl | decide +kernel
  have row7 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 7 = [] := by
    have h : 7*4 ≤ 41 ∧ 7*2 ≤ 52 ∧ 7*slack (4,2) ≤ 4 ∧ 7*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 4 13 38 4 2).map (7::·) = []
    rw [sub230]
    first | rfl | decide +kernel
  have row8 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 8 = [] := by
    have h : 8*4 ≤ 41 ∧ 8*2 ≤ 52 ∧ 8*slack (4,2) ≤ 4 ∧ 8*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 3 9 36 4 2).map (8::·) = []
    rw [sub231]
    first | rfl | decide +kernel
  have row9 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 9 = [] := by
    have h : 9*4 ≤ 41 ∧ 9*2 ≤ 52 ∧ 9*slack (4,2) ≤ 4 ∧ 9*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 2 5 34 4 2).map (9::·) = []
    rw [sub232]
    first | rfl | decide +kernel
  have row10 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 10 = [] := by
    have h : 10*4 ≤ 41 ∧ 10*2 ≤ 52 ∧ 10*slack (4,2) ≤ 4 ∧ 10*five (4,2) ≤ 2 := by decide
    rw [enumerateBranch, if_pos h]
    change (enumerate (coreTypes.drop 3) 1 1 32 4 2).map (10::·) = []
    rw [sub233]
    first | rfl | decide +kernel
  have row11 : enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2 11 = [] := by
    have h : ¬ (11*4 ≤ 41 ∧ 11*2 ≤ 52 ∧ 11*slack (4,2) ≤ 4 ∧ 11*five (4,2) ≤ 2) := by decide
    rw [enumerateBranch, if_neg h]
  change enumerate ((4,2)::coreTypes.drop 3) 11 41 52 4 2 = [unpack 22 8591015936, unpack 22 73014542336, unpack 22 137439047936, unpack 22 12884926736, unpack 22 12884930561, unpack 22 73282908161, unpack 22 77309436161, unpack 22 141733945361, unpack 22 206158454786]
  rw [enumerate_step (4,2) (coreTypes.drop 3) 11 41 52 4 2 (by decide)]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].flatMap (enumerateBranch (4,2) (coreTypes.drop 3) 11 41 52 4 2) = [unpack 22 8591015936, unpack 22 73014542336, unpack 22 137439047936, unpack 22 12884926736, unpack 22 12884930561, unpack 22 73282908161, unpack 22 77309436161, unpack 22 141733945361, unpack 22 206158454786]
  simp only [List.flatMap_cons,List.flatMap_nil,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11]
  first | rfl | decide +kernel

theorem sub235 : enumerate (coreTypes.drop 6) 10 36 48 3 1 = [] := by decide +kernel

theorem sub236 : enumerate (coreTypes.drop 6) 9 32 43 3 1 = [] := by decide +kernel

theorem sub237 : enumerate (coreTypes.drop 6) 8 28 38 3 1 = [] := by decide +kernel

theorem sub238 : enumerate (coreTypes.drop 6) 7 24 33 3 1 = [] := by decide +kernel

theorem sub239 : enumerate (coreTypes.drop 6) 6 20 28 3 1 = [] := by decide +kernel

theorem sub240 : enumerate (coreTypes.drop 6) 5 16 23 3 1 = [] := by decide +kernel

theorem sub241 : enumerate (coreTypes.drop 6) 4 12 18 3 1 = [unpack 18 2162689] := by decide +kernel

theorem sub242 : enumerate (coreTypes.drop 6) 3 8 13 3 1 = [] := by decide +kernel

theorem sub243 : enumerate (coreTypes.drop 6) 2 4 8 3 1 = [] := by decide +kernel

theorem sub244 : enumerate (coreTypes.drop 6) 1 0 3 3 1 = [] := by decide +kernel


end N5Reduction.Core28Histograms.Enum61
