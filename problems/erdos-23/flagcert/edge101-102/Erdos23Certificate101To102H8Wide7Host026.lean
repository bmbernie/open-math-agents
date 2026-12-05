import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root26_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 0) = -5025766789580383779082934041843200 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 0 = [11, 9, 9, 9, 9, 9, 8, 7, 5, 5, 8, 8, 9, 3, 5, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 1) = -2488939640506085117467589028864000 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 1 = [7, 9, 9, 6, 9, 9, 5, 11, 8, 8, 3, 3, 1, 8, 4, 4, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 2) = -3531800319550489099267569111312000 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 2 = [7, 6, 6, 9, 5, 5, 9, 3, 8, 8, 1, 1, 3, 2, 4, 4, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 3) = 536000637781618342056680480092800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 3 = [7, 6, 6, 5, 5, 5, 6, 3, 3, 3, 1, 1, 1, 2, 1, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 4) = 1346804768418472470104279801164800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 4 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 5) = 1346804768418472470104279801164800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 5 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 6) = -1228318409968865218472348924352000 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 6 = [6, 2, 2, 2, 6, 5, 5, 1, 1, 0, 3, 4, 4, 1, 1, 2, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked26 : score (Erd23Core.matrix 7 133259) = -9045214984987259932025201023948800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root26_0, root26_1, root26_2, root26_3, root26_4, root26_5, root26_6]
  decide +kernel

private theorem root27_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 0) = -5398503858864388872978790401158400 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 0 = [11, 9, 9, 8, 9, 8, 8, 5, 5, 3, 8, 9, 8, 5, 3, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 1) = -174734204704292156693829612537600 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 1 = [7, 9, 6, 5, 9, 5, 5, 8, 8, 3, 3, 1, 0, 4, 3, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 2) = -174734204704292156693829612537600 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 2 = [7, 6, 9, 5, 5, 9, 5, 8, 3, 8, 1, 3, 0, 4, 1, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 3) = -642004324461853980058624495564800 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 3 = [7, 6, 5, 5, 5, 6, 5, 3, 3, 3, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 4) = -869084903870583555294671118048000 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 4 = [6, 6, 5, 5, 2, 2, 1, 1, 1, 0, 3, 4, 3, 3, 3, 3, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 5) = -869084903870583555294671118048000 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 1, 0, 3, 4, 3, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 6) = 420386490135082800821651940950400 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 6 = [2, 2, 2, 1, 2, 1, 2, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked27 : score (Erd23Core.matrix 7 4235) = -7707759910340911476192764416944000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root27_0, root27_1, root27_2, root27_3, root27_4, root27_5, root27_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
