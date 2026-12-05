import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root80_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 0) = -1534599923342960318113391083315200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 0 = [10, 11, 9, 10, 9, 7, 7, 10, 9, 7, 9, 5, 7, 9, 9, 5, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 1) = 4603195557735392284257896948966400 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 1 = [10, 7, 9, 10, 9, 11, 11, 10, 9, 11, 5, 9, 10, 5, 5, 9, 9, 8, 11, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 2) = -1231236465700728843745675152451200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 2 = [10, 7, 6, 10, 9, 8, 11, 6, 9, 8, 5, 6, 10, 2, 5, 6, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 3) = 1514705566719704803565232534192000 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 3 = [10, 6, 7, 7, 6, 5, 7, 2, 1, 0, 8, 9, 10, 6, 5, 7, 4, 5, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 4) = 4549675500732549407168467127347200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 4 = [7, 6, 10, 6, 6, 9, 6, 8, 3, 8, 2, 5, 2, 6, 2, 6, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 5) = 1222008053448972903434504273059200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 5 = [6, 7, 10, 7, 2, 6, 2, 5, 0, 5, 6, 8, 6, 9, 7, 9, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 6) = 1514705566719704803565232534192000 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 6 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 2, 10, 8, 9, 5, 7, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked80 : score (Erd23Core.matrix 7 215155) = 10638453856312635040132267181990400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root80_0, root80_1, root80_2, root80_3, root80_4, root80_5, root80_6]
  decide +kernel

private theorem root81_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 0) = -4831620074711821688356480369132800 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 0 = [10, 11, 9, 9, 9, 7, 5, 10, 9, 5, 9, 5, 7, 9, 10, 5, 5, 5, 0, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 1) = -615159279100415055161539454716800 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 1 = [10, 7, 9, 6, 9, 11, 8, 10, 6, 8, 5, 9, 6, 5, 2, 4, 9, 4, 8, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 2) = -615159279100415055161539454716800 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 2 = [10, 7, 6, 9, 9, 8, 11, 6, 10, 8, 5, 6, 9, 2, 5, 4, 4, 9, 8, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 3) = -3965697800630484344431919302435200 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 3 = [10, 6, 7, 5, 6, 5, 7, 2, 2, 0, 8, 9, 9, 6, 4, 5, 4, 6, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 4) = -615159279100415055161539454716800 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 4 = [7, 6, 10, 9, 6, 9, 10, 8, 8, 11, 2, 5, 5, 6, 4, 9, 4, 6, 9, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 5) = -3965697800630484344431919302435200 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 5 = [6, 7, 10, 5, 2, 6, 2, 5, 0, 7, 6, 8, 4, 9, 5, 9, 4, 2, 6, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 6) = -3965697800630484344431919302435200 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 6 = [6, 2, 6, 2, 7, 10, 5, 5, 0, 7, 6, 8, 4, 4, 2, 6, 9, 5, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked81 : score (Erd23Core.matrix 7 673907) = -18574191313904519887136856640588800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root81_0, root81_1, root81_2, root81_3, root81_4, root81_5, root81_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
