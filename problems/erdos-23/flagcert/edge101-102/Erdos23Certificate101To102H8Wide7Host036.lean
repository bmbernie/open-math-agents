import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root36_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 0) = 7676548370059747581755713894579200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 0 = [9, 9, 8, 8, 5, 6, 5, 3, 4, 3, 5, 4, 3, 5, 6, 3, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 1) = 454937032575996935652620960227200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 1 = [9, 6, 5, 5, 8, 9, 8, 3, 4, 3, 4, 5, 3, 1, 2, 0, 5, 4, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 2) = 454937032575996935652620960227200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 2 = [6, 9, 5, 5, 8, 4, 3, 8, 9, 3, 4, 2, 1, 3, 5, 0, 4, 5, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 3) = 5338450503336091471868437919712000 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 3 = [6, 5, 9, 5, 2, 4, 1, 3, 1, 3, 4, 8, 3, 8, 4, 8, 4, 2, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 4) = 5338450503336091471868437919712000 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 4 = [6, 2, 1, 4, 5, 5, 9, 1, 3, 3, 4, 3, 8, 2, 4, 3, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 5) = -92915120565167983757938085961600 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 5 = [2, 6, 1, 1, 4, 2, 1, 3, 3, 1, 5, 1, 0, 5, 5, 1, 4, 3, 2, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 6) = -92915120565167983757938085961600 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 6 = [2, 2, 4, 1, 1, 6, 1, 3, 1, 3, 1, 5, 0, 4, 2, 3, 5, 1, 5, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked36 : score (Erd23Core.matrix 7 532755) = 19077493200753588429281955482534400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root36_0, root36_1, root36_2, root36_3, root36_4, root36_5, root36_6]
  decide +kernel

private theorem root37_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 0) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 0 = [9, 9, 8, 8, 5, 6, 5, 3, 4, 4, 5, 4, 3, 5, 6, 4, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 1) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 1 = [9, 6, 5, 5, 8, 9, 8, 3, 4, 4, 4, 5, 3, 1, 2, 1, 5, 4, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 2) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 2 = [6, 9, 5, 5, 8, 4, 3, 8, 9, 4, 4, 2, 1, 3, 5, 1, 4, 5, 2, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 3) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 3 = [6, 5, 9, 5, 2, 4, 1, 3, 1, 5, 4, 8, 3, 8, 4, 9, 4, 2, 5, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 4) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 4 = [6, 2, 1, 4, 5, 5, 9, 1, 3, 5, 4, 3, 8, 2, 4, 5, 4, 8, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 5) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 5 = [2, 6, 1, 4, 4, 2, 4, 3, 8, 5, 5, 1, 3, 5, 9, 5, 4, 8, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 6) = 5164342309964501994294552400243200 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 6 = [2, 2, 4, 4, 1, 6, 4, 3, 5, 8, 1, 5, 3, 4, 6, 8, 5, 5, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked37 : score (Erd23Core.matrix 7 1581331) = 36150396169751513960061866801702400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root37_0, root37_1, root37_2, root37_3, root37_4, root37_5, root37_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
