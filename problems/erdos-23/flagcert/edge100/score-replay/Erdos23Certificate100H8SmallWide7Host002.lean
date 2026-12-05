import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root2_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 0) = -70099711016620070894595461361725184000 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 0 = [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 1) = -70099711016620070894595461361725184000 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 1 = [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 2) = -70099711016620070894595461361725184000 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 2 = [4, 1, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 3) = -70099711016620070894595461361725184000 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 3 = [4, 1, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 4) = 53809883388485061257140768914149606400 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 4 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 5) = 53809883388485061257140768914149606400 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 5 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 6) = 53809883388485061257140768914149606400 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 6 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked2 : score (Erd23Core.matrix 7 33) = -118969193901025099806959538704451916800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root2_0, root2_1, root2_2, root2_3, root2_4, root2_5, root2_6]
  decide +kernel

private theorem root3_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 0) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 0 = [4, 3, 3, 3, 3, 3, 3, 4, 3, 3, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 1) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 1 = [4, 3, 3, 3, 3, 3, 3, 4, 3, 3, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 2) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 2 = [4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 3) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 3 = [4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 4) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 4 = [1, 1, 4, 1, 1, 3, 0, 3, 0, 3, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 5) = -83259776438126241121940555947296672000 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 5 = [1, 1, 4, 1, 1, 3, 0, 3, 0, 3, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 6) = 156181061781150102967561191854234265600 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 6 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked3 : score (Erd23Core.matrix 7 16417) = -343377596847607343764082143829545766400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root3_0, root3_1, root3_2, root3_3, root3_4, root3_5, root3_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
