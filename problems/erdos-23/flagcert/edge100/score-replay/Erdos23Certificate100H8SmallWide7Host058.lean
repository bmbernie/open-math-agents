import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root58_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 0) = -39239599805217105845002656086180390400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 0 = [10, 8, 8, 8, 5, 5, 5, 3, 3, 3, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 1) = -39239599805217105845002656086180390400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 1 = [10, 5, 5, 5, 8, 8, 8, 3, 3, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 2) = -39239599805217105845002656086180390400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 2 = [10, 5, 5, 5, 8, 8, 8, 3, 3, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 3) = -39239599805217105845002656086180390400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 3 = [10, 5, 5, 5, 5, 5, 5, 0, 0, 0, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 4) = 99295292255090402486539540816616678400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 4 = [2, 2, 1, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 5) = 99295292255090402486539540816616678400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 5 = [2, 2, 1, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root58_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51) 6) = 99295292255090402486539540816616678400 := by
  have bank : codeBank (Erd23Core.matrix 7 51) 6 = [2, 2, 1, 1, 2, 1, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked58 : score (Erd23Core.matrix 7 51) = 140927477544402784079607998105128473600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root58_0, root58_1, root58_2, root58_3, root58_4, root58_5, root58_6]
  decide +kernel

private theorem root59_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 0) = -10424711878418312289959812369023168000 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 0 = [10, 8, 8, 8, 5, 5, 5, 4, 3, 3, 5, 5, 5, 4, 3, 3, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 1) = -10424711878418312289959812369023168000 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 1 = [10, 5, 5, 5, 8, 8, 8, 4, 3, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 2) = -10424711878418312289959812369023168000 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 2 = [10, 5, 5, 5, 8, 8, 8, 4, 3, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 3) = -10424711878418312289959812369023168000 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 3 = [10, 5, 5, 5, 5, 5, 5, 1, 0, 0, 8, 8, 8, 4, 3, 3, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 4) = -32391565276268803981101455205335059200 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 4 = [2, 2, 4, 1, 2, 4, 1, 3, 0, 3, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 5) = -32391565276268803981101455205335059200 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 5 = [2, 2, 4, 1, 2, 4, 1, 3, 0, 3, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root59_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16435) 6) = 115936341320452071885690445506677145600 := by
  have bank : codeBank (Erd23Core.matrix 7 16435) 6 = [2, 2, 1, 1, 2, 1, 1, 0, 0, 1, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked59 : score (Erd23Core.matrix 7 16435) = 9454363254241214763648285619914355200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root59_0, root59_1, root59_2, root59_3, root59_4, root59_5, root59_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
