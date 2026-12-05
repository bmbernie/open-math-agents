import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root4_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 0) = 614088662943545290735924728008678400 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 0 = [4, 3, 3, 8, 3, 3, 8, 4, 8, 8, 1, 1, 4, 1, 3, 3, 1, 3, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 1) = -183031427083319132615109552930220800 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 1 = [4, 3, 3, 5, 3, 3, 5, 4, 5, 5, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 2) = -107187053535560918992247953749417600 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 2 = [4, 1, 1, 2, 3, 3, 4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 3) = -107187053535560918992247953749417600 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 3 = [4, 1, 1, 2, 3, 3, 4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 4) = -107187053535560918992247953749417600 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 4 = [1, 1, 4, 2, 1, 3, 1, 3, 1, 4, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 5) = -107187053535560918992247953749417600 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 5 = [1, 1, 4, 2, 1, 3, 1, 3, 1, 4, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root4_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49185) 6) = -183031427083319132615109552930220800 := by
  have bank : codeBank (Erd23Core.matrix 7 49185) 6 = [5, 5, 5, 5, 4, 3, 3, 3, 3, 4, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked4 : score (Erd23Core.matrix 7 49185) = -180722405365336650463286192849433600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root4_0, root4_1, root4_2, root4_3, root4_4, root4_5, root4_6]
  decide +kernel

private theorem root5_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 0) = 70921040767751543461619943322368000 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 0 = [4, 8, 3, 3, 8, 3, 3, 8, 8, 3, 4, 1, 1, 3, 3, 0, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 1) = -68279913371088676380623977306368000 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 1 = [4, 5, 3, 3, 5, 3, 3, 5, 5, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 2) = 46074729861581630658365157446620800 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 2 = [4, 2, 1, 1, 4, 3, 3, 1, 1, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 3) = 46074729861581630658365157446620800 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 3 = [4, 2, 1, 1, 4, 3, 3, 1, 1, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 4) = -68279913371088676380623977306368000 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 4 = [5, 5, 5, 5, 4, 3, 3, 3, 3, 3, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 5) = 22696756305812046182750721671606400 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 5 = [1, 1, 2, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root5_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 97) 6) = 22696756305812046182750721671606400 := by
  have bank : codeBank (Erd23Core.matrix 7 97) 6 = [1, 1, 2, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked5 : score (Erd23Core.matrix 7 97) = 71904186360361544382603746946086400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root5_0, root5_1, root5_2, root5_3, root5_4, root5_5, root5_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
