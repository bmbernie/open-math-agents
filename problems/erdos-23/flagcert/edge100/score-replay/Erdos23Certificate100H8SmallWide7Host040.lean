import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root40_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 0) = -475083496140788623471196807065564800 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 0 = [9, 9, 8, 10, 5, 6, 7, 4, 5, 5, 5, 4, 5, 6, 7, 5, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 1) = -29189963677903244305415031623835456000 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 1 = [9, 6, 5, 10, 8, 9, 11, 4, 8, 8, 4, 5, 9, 2, 6, 5, 6, 8, 9, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 2) = -29189963677903244305415031623835456000 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 2 = [6, 9, 5, 10, 8, 4, 8, 9, 11, 8, 4, 2, 6, 5, 9, 5, 6, 8, 4, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 3) = 374830985819415206287918709456659200 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 3 = [6, 5, 9, 7, 2, 4, 2, 5, 0, 3, 4, 8, 6, 9, 5, 9, 6, 2, 4, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 4) = 374830985819415206287918709456659200 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 4 = [6, 2, 4, 2, 5, 9, 7, 5, 0, 3, 4, 8, 6, 6, 2, 4, 9, 5, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 5) = 75631393015133274016270545840410188800 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 5 = [2, 6, 4, 2, 4, 6, 2, 8, 3, 3, 5, 5, 2, 9, 6, 4, 9, 4, 6, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 6) = -475083496140788623471196807065564800 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 6 = [10, 7, 5, 5, 5, 7, 5, 0, 1, 1, 9, 9, 8, 5, 6, 4, 5, 4, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked40 : score (Erd23Core.matrix 7 221459) = 17050960638684038571073926397521465600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root40_0, root40_1, root40_2, root40_3, root40_4, root40_5, root40_6]
  decide +kernel

private theorem root41_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 0) = 5271065224320284899209078949255593600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 0 = [9, 9, 8, 9, 5, 6, 6, 4, 3, 3, 5, 4, 6, 6, 7, 5, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 1) = 5271065224320284899209078949255593600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 1 = [9, 6, 5, 6, 8, 9, 9, 4, 3, 3, 4, 5, 6, 2, 2, 1, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 2) = -50173390108033840514485375377826867200 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 2 = [6, 9, 5, 9, 8, 4, 9, 9, 11, 8, 4, 2, 6, 5, 8, 3, 6, 9, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 3) = -50173390108033840514485375377826867200 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 3 = [6, 5, 9, 9, 2, 4, 6, 5, 3, 8, 4, 8, 9, 9, 8, 11, 6, 6, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 4) = 5271065224320284899209078949255593600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 4 = [6, 2, 4, 1, 5, 9, 7, 5, 1, 3, 4, 8, 5, 6, 2, 3, 9, 6, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 5) = 5271065224320284899209078949255593600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 5 = [2, 6, 4, 1, 4, 6, 2, 8, 5, 3, 5, 5, 1, 9, 7, 3, 9, 6, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 6) = 48402299183207812759538298963188179200 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 6 = [6, 6, 1, 1, 9, 7, 5, 3, 5, 1, 9, 5, 3, 5, 7, 1, 9, 9, 6, 6] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked41 : score (Erd23Core.matrix 7 418067) = -30860220135578728672596135995443180800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root41_0, root41_1, root41_2, root41_3, root41_4, root41_5, root41_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
