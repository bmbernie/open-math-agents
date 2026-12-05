import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root26_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 0) = -39163476853342436392253622499932614400 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 0 = [11, 9, 9, 9, 9, 9, 8, 7, 5, 5, 8, 8, 9, 3, 5, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 1) = 12404068868605787173292267779969996800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 1 = [7, 9, 9, 6, 9, 9, 5, 11, 8, 8, 3, 3, 1, 8, 4, 4, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 2) = 41606403893575050459146695471064332800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 2 = [7, 6, 6, 9, 5, 5, 9, 3, 8, 8, 1, 1, 3, 2, 4, 4, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 3) = -43395192488005125243545484339689318400 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 3 = [7, 6, 6, 5, 5, 5, 6, 3, 3, 3, 1, 1, 1, 2, 1, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 4) = -24967279382986809379819509458447836800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 4 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 5) = -24967279382986809379819509458447836800 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 5 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 6) = -7088322209392520902031786220262694400 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 6 = [6, 2, 2, 2, 6, 5, 5, 1, 1, 0, 3, 4, 4, 1, 1, 2, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked26 : score (Erd23Core.matrix 7 133259) = -85571077554532863665030948725745971200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root26_0, root26_1, root26_2, root26_3, root26_4, root26_5, root26_6]
  decide +kernel

private theorem root27_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 0) = -37571867066317749474881872412984995200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 0 = [11, 9, 9, 8, 9, 8, 8, 5, 5, 3, 8, 9, 8, 5, 3, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 1) = 21365961914063489159166806228638147200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 1 = [7, 9, 6, 5, 9, 5, 5, 8, 8, 3, 3, 1, 0, 4, 3, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 2) = 21365961914063489159166806228638147200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 2 = [7, 6, 9, 5, 5, 9, 5, 8, 3, 8, 1, 3, 0, 4, 1, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 3) = -31236258066449821748715681813125980800 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 3 = [7, 6, 5, 5, 5, 6, 5, 3, 3, 3, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 4) = -44506218542924602847944488349907654400 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 4 = [6, 6, 5, 5, 2, 2, 1, 1, 1, 0, 3, 4, 3, 3, 3, 3, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 5) = -44506218542924602847944488349907654400 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 1, 0, 3, 4, 3, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 6) = 67808540421697500916122960064214755200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 6 = [2, 2, 2, 1, 2, 1, 2, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked27 : score (Erd23Core.matrix 7 4235) = -47280097968792297685029958404435235200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root27_0, root27_1, root27_2, root27_3, root27_4, root27_5, root27_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
