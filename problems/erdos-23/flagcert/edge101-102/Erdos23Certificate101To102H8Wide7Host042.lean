import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root42_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 0) = 3346927739170600679309678619340800 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 0 = [9, 9, 8, 8, 6, 5, 5, 3, 3, 3, 6, 3, 3, 5, 5, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 1) = 3346927739170600679309678619340800 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 1 = [9, 6, 5, 5, 9, 8, 8, 3, 3, 3, 6, 3, 3, 1, 1, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 2) = 3346927739170600679309678619340800 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 2 = [6, 9, 5, 5, 9, 3, 3, 8, 8, 3, 6, 1, 1, 3, 3, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 3) = 3346927739170600679309678619340800 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 3 = [6, 9, 5, 5, 6, 1, 1, 3, 3, 0, 9, 3, 3, 8, 8, 3, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 4) = 3346927739170600679309678619340800 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 4 = [6, 6, 1, 1, 9, 5, 5, 3, 3, 0, 9, 3, 3, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 5) = -596512189701002433077995594896000 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 5 = [2, 2, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 6) = -596512189701002433077995594896000 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 6 = [2, 2, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked42 : score (Erd23Core.matrix 7 787) = 15541614316450998530392401906912000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root42_0, root42_1, root42_2, root42_3, root42_4, root42_5, root42_6]
  decide +kernel

private theorem root43_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 0) = 3856263924882723708025528230528000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 0 = [9, 9, 8, 8, 6, 5, 5, 3, 3, 4, 6, 3, 3, 5, 5, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 1) = 3856263924882723708025528230528000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 1 = [9, 6, 5, 5, 9, 8, 8, 3, 3, 4, 6, 3, 3, 1, 1, 1, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 2) = 3856263924882723708025528230528000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 2 = [6, 9, 5, 5, 9, 3, 3, 8, 8, 4, 6, 1, 1, 3, 3, 1, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 3) = 3856263924882723708025528230528000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 3 = [6, 9, 5, 5, 6, 1, 1, 3, 3, 1, 9, 3, 3, 8, 8, 4, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 4) = 3856263924882723708025528230528000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 4 = [6, 6, 1, 1, 9, 5, 5, 3, 3, 1, 9, 3, 3, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 5) = -5346849942314001884210066465616000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 5 = [2, 2, 1, 4, 1, 2, 4, 1, 3, 3, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 6) = -5346849942314001884210066465616000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 6 = [2, 2, 1, 4, 1, 2, 4, 1, 3, 3, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked43 : score (Erd23Core.matrix 7 1049363) = 8587619739785614771707508221408000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root43_0, root43_1, root43_2, root43_3, root43_4, root43_5, root43_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
