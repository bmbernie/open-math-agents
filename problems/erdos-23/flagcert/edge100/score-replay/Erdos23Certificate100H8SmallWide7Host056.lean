import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root56_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 0) = -28307584854588035772687062242318550400 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 0 = [9, 9, 10, 9, 6, 7, 6, 5, 3, 5, 6, 5, 6, 7, 7, 7, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 1) = -1687607388907278931788968807140636800 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 1 = [9, 6, 10, 6, 9, 11, 9, 8, 3, 8, 6, 9, 6, 6, 2, 6, 9, 7, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 2) = 117211794589966557463208866112670489600 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 2 = [6, 9, 10, 9, 9, 8, 9, 11, 11, 11, 6, 6, 6, 9, 8, 9, 9, 10, 9, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 3) = -1687607388907278931788968807140636800 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 3 = [6, 9, 7, 9, 6, 2, 6, 3, 8, 3, 9, 6, 9, 9, 11, 9, 6, 10, 6, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 4) = -28307584854588035772687062242318550400 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 4 = [6, 6, 2, 1, 9, 7, 7, 3, 5, 0, 9, 6, 5, 6, 7, 1, 9, 10, 7, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 5) = -28307584854588035772687062242318550400 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 5 = [10, 7, 5, 5, 5, 7, 7, 1, 1, 0, 9, 9, 9, 6, 6, 3, 6, 6, 7, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root56_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 400147) 6) = -28307584854588035772687062242318550400 := by
  have bank : codeBank (Erd23Core.matrix 7 400147) 6 = [6, 6, 1, 2, 9, 7, 7, 5, 3, 0, 9, 5, 6, 7, 6, 1, 10, 9, 7, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked56 : score (Erd23Core.matrix 7 400147) = 606240393799856508882679529115014400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root56_0, root56_1, root56_2, root56_3, root56_4, root56_5, root56_6]
  decide +kernel

private theorem root57_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 0) = -18648206407331867999964613087028361600 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 0 = [9, 9, 10, 11, 6, 7, 9, 5, 8, 10, 6, 5, 8, 7, 9, 10, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 1) = -2885573438462220534321551785364745600 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 1 = [9, 6, 10, 7, 9, 11, 9, 8, 5, 10, 6, 9, 3, 6, 1, 7, 9, 5, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 2) = -2885573438462220534321551785364745600 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 2 = [6, 9, 10, 7, 9, 8, 5, 11, 9, 10, 6, 6, 1, 9, 3, 7, 9, 5, 5, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 3) = 38423819178838681826568706717198704000 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 3 = [6, 9, 7, 6, 6, 2, 2, 3, 4, 2, 9, 6, 3, 9, 8, 6, 6, 5, 2, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 4) = 38423819178838681826568706717198704000 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 4 = [6, 6, 2, 2, 9, 7, 6, 3, 4, 2, 9, 6, 3, 6, 5, 2, 9, 8, 6, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 5) = -18648206407331867999964613087028361600 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 5 = [10, 7, 5, 10, 5, 7, 10, 1, 5, 5, 9, 9, 11, 6, 9, 8, 6, 8, 9, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root57_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1088275) 6) = 75940262134984142796207537690555110400 := by
  have bank : codeBank (Erd23Core.matrix 7 1088275) 6 = [7, 6, 5, 10, 5, 6, 10, 4, 8, 8, 1, 1, 7, 2, 6, 5, 2, 5, 6, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked57 : score (Erd23Core.matrix 7 1088275) = 109720340801073329380772621380166304000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root57_0, root57_1, root57_2, root57_3, root57_4, root57_5, root57_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
