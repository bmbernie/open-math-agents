import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root44_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 0) = -150891598784032645894782784966224000 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 0 = [9, 9, 11, 8, 6, 9, 5, 8, 3, 8, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 1) = 171366264253120688855451224910633600 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 1 = [9, 6, 7, 5, 9, 9, 8, 5, 3, 5, 6, 3, 3, 1, 1, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 2) = 171366264253120688855451224910633600 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 2 = [6, 9, 7, 5, 9, 5, 3, 9, 8, 5, 6, 1, 1, 3, 3, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 3) = 98142378144451974499324811276131200 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 3 = [6, 9, 6, 5, 6, 2, 1, 4, 3, 1, 9, 3, 3, 8, 8, 3, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 4) = 98142378144451974499324811276131200 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 4 = [6, 6, 2, 1, 9, 6, 5, 4, 3, 1, 9, 3, 3, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 5) = 64571470003857453200719009461129600 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 5 = [7, 6, 5, 5, 5, 6, 5, 4, 3, 3, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root44_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1811) 6) = 17529918130376254053633961896163200 := by
  have bank : codeBank (Erd23Core.matrix 7 1811) 6 = [2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked44 : score (Erd23Core.matrix 7 1811) = 470227074145346388069122258764598400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root44_0, root44_1, root44_2, root44_3, root44_4, root44_5, root44_6]
  decide +kernel

private theorem root45_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 0) = 314266272140315160769371503221324800 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 0 = [9, 9, 11, 11, 6, 9, 9, 8, 8, 11, 6, 8, 8, 9, 9, 11, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 1) = 58581217473263499713085005140368000 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 1 = [9, 6, 7, 7, 9, 9, 9, 5, 5, 7, 6, 3, 3, 1, 1, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 2) = 58581217473263499713085005140368000 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 2 = [6, 9, 7, 7, 9, 5, 5, 9, 9, 7, 6, 1, 1, 3, 3, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 3) = -22093434930704056802521440728572800 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 3 = [6, 9, 6, 6, 6, 2, 2, 4, 4, 2, 9, 3, 3, 8, 8, 3, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 4) = -22093434930704056802521440728572800 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 4 = [6, 6, 2, 2, 9, 6, 6, 4, 4, 2, 9, 3, 3, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 5) = 29319369156836154059382649428220800 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 5 = [7, 6, 5, 7, 5, 6, 7, 4, 5, 5, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root45_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34579) 6) = 29319369156836154059382649428220800 := by
  have bank : codeBank (Erd23Core.matrix 7 34579) 6 = [7, 6, 5, 7, 5, 6, 7, 4, 5, 5, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked45 : score (Erd23Core.matrix 7 34579) = 445880575539106354709263930901356800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root45_0, root45_1, root45_2, root45_3, root45_4, root45_5, root45_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
