import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root92_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 0) = 113955248306283930933526170365241600 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 0 = [10, 10, 9, 8, 7, 7, 5, 7, 5, 6, 7, 5, 5, 5, 5, 4, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 1) = -857107987026090058653179911703424000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 1 = [10, 10, 9, 5, 11, 11, 8, 11, 8, 9, 10, 9, 5, 9, 5, 5, 11, 8, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 2) = -282253538979182014880554076394297600 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 2 = [10, 10, 6, 5, 11, 8, 8, 8, 8, 4, 10, 6, 5, 6, 5, 2, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 3) = 113955248306283930933526170365241600 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 3 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 1, 10, 9, 8, 7, 5, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 4) = 113955248306283930933526170365241600 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 4 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 1, 10, 9, 8, 7, 5, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 5) = 216219586135512042780599398158432000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 5 = [6, 7, 7, 9, 2, 2, 4, 0, 3, 3, 6, 6, 8, 7, 9, 9, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 6) = -43492322939343877393191214789910400 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 6 = [2, 2, 2, 6, 2, 2, 4, 0, 3, 3, 2, 2, 5, 2, 6, 6, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked92 : score (Erd23Core.matrix 7 1051059) = -624768517890252115345747293633475200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root92_0, root92_1, root92_2, root92_3, root92_4, root92_5, root92_6]
  decide +kernel

private theorem root93_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 0) = -322485170972815298188875851879500800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 0 = [10, 10, 10, 8, 7, 7, 5, 7, 5, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 1) = 1082608338110694642415400126075596800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 1 = [10, 10, 10, 5, 11, 11, 8, 11, 8, 8, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 2) = 1082608338110694642415400126075596800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 2 = [10, 10, 10, 5, 11, 11, 8, 11, 8, 8, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 3) = -322485170972815298188875851879500800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 3 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 4) = -322485170972815298188875851879500800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 4 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 5) = -322485170972815298188875851879500800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 5 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 6) = 926654016083638782679958229580800 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 6 = [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked93 : score (Erd23Core.matrix 7 6579) = 876202646346211730857976802862771200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root93_0, root93_1, root93_2, root93_3, root93_4, root93_5, root93_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
