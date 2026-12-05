import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root14_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 0) = 153410868091701549686143418909432601600 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 0 = [8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 1) = -39046942906855881389960102857928390400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 1 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 2) = -39046942906855881389960102857928390400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 2 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 3) = 7803755686521923040964147186488182400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 3 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 4) = 7803755686521923040964147186488182400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 4 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 5) = 7803755686521923040964147186488182400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 5 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 6) = 7803755686521923040964147186488182400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 6 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked14 : score (Erd23Core.matrix 7 3) = 106532005024077479070079801939528550400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root14_0, root14_1, root14_2, root14_3, root14_4, root14_5, root14_6]
  decide +kernel

private theorem root15_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 0) = 49388925792464426352101709707952220800 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 0 = [11, 8, 8, 8, 8, 8, 8, 3, 3, 3, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 1) = -24320174664213754482985535548756252800 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 1 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 2) = -24320174664213754482985535548756252800 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 2 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 3) = -24320174664213754482985535548756252800 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 3 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 4) = 3301881067413982928491231559794819200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 4 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 5) = 3301881067413982928491231559794819200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 5 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 6) = 3301881067413982928491231559794819200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 6 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked15 : score (Erd23Core.matrix 7 11) = -13665954997934888311381202258932080000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root15_0, root15_1, root15_2, root15_3, root15_4, root15_5, root15_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
