import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root8_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 0) = -4271716770286121829884402106854400 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 0 = [4, 8, 8, 5, 8, 8, 5, 11, 9, 9, 4, 4, 1, 8, 3, 3, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 1) = 4016792049975283200831733012473600 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 1 = [4, 5, 5, 8, 5, 5, 8, 7, 9, 9, 1, 1, 4, 0, 3, 3, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 2) = -2235984469942744981033933157568000 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 2 = [4, 2, 2, 2, 4, 4, 3, 2, 1, 1, 3, 3, 4, 0, 1, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 3) = -2235984469942744981033933157568000 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 3 = [4, 2, 2, 2, 4, 4, 3, 2, 1, 1, 3, 3, 4, 0, 1, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 4) = -909710305456495545886361869036800 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 4 = [5, 5, 7, 6, 4, 5, 3, 5, 3, 5, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 5) = -909710305456495545886361869036800 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 5 = [5, 5, 7, 6, 4, 5, 3, 5, 3, 5, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root8_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66657) 6) = -1211549220220745196238130231472000 := by
  have bank : codeBank (Erd23Core.matrix 7 66657) 6 = [5, 5, 6, 6, 1, 1, 1, 1, 1, 2, 4, 3, 3, 3, 3, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked8 : score (Erd23Core.matrix 7 66657) = -7757863491330064879131389379062400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root8_0, root8_1, root8_2, root8_3, root8_4, root8_5, root8_6]
  decide +kernel

private theorem root9_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 0) = -7898682206624499431037761261443200 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 0 = [4, 8, 8, 4, 8, 8, 3, 11, 8, 8, 4, 4, 2, 8, 4, 4, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 1) = -1067037420309005123544516951369600 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 1 = [4, 5, 5, 4, 5, 5, 3, 7, 5, 5, 1, 1, 2, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 2) = 10737037943462305153906371066384000 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 2 = [4, 2, 2, 4, 4, 4, 8, 2, 4, 4, 3, 3, 8, 0, 3, 3, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 3) = 1744278935363169793941219586473600 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 3 = [4, 2, 2, 1, 4, 4, 5, 2, 1, 1, 3, 3, 5, 0, 0, 0, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 4) = -1067037420309005123544516951369600 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 4 = [5, 5, 7, 5, 4, 5, 4, 5, 3, 5, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 5) = -1067037420309005123544516951369600 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 5 = [5, 5, 7, 5, 4, 5, 4, 5, 3, 5, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root9_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 132193) 6) = 1744278935363169793941219586473600 := by
  have bank : codeBank (Erd23Core.matrix 7 132193) 6 = [4, 1, 2, 2, 5, 4, 4, 1, 1, 2, 5, 3, 3, 0, 0, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked9 : score (Erd23Core.matrix 7 132193) = 3125801346637129940117498123779200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root9_0, root9_1, root9_2, root9_3, root9_4, root9_5, root9_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
