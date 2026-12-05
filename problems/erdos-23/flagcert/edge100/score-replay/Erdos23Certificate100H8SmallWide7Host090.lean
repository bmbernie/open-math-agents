import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root90_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 0) = 10503700195750658744950239048986659200 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 0 = [10, 10, 9, 9, 7, 7, 7, 7, 7, 7, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 1) = -10264796358576876953200398695376038400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 1 = [10, 10, 9, 9, 11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 2) = 134230961412295948046953428963929164800 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 2 = [10, 10, 6, 6, 11, 8, 8, 8, 8, 3, 10, 6, 6, 6, 6, 2, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 3) = 10503700195750658744950239048986659200 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 3 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 4) = 10503700195750658744950239048986659200 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 4 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 5) = -31289725317757128377914900712524060800 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 5 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 6) = -31289725317757128377914900712524060800 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 6 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked90 : score (Erd23Core.matrix 7 68019) = 92897815005456790572773945990464982400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root90_0, root90_1, root90_2, root90_3, root90_4, root90_5, root90_6]
  decide +kernel

private theorem root91_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 0) = 37740275595879795479525728015570636800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 0 = [10, 10, 9, 9, 7, 7, 5, 7, 5, 5, 7, 5, 7, 5, 7, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 1) = -24514435567163821954554496237243392000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 1 = [10, 10, 9, 6, 11, 11, 8, 11, 8, 8, 10, 9, 6, 9, 6, 4, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 2) = -24514435567163821954554496237243392000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 2 = [10, 10, 6, 9, 11, 8, 11, 8, 11, 8, 10, 6, 9, 6, 9, 4, 8, 11, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 3) = 37740275595879795479525728015570636800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 3 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 4) = 37740275595879795479525728015570636800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 4 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 5) = 2883963524768196021184734040863600000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 5 = [6, 7, 7, 5, 2, 2, 2, 0, 0, 0, 6, 6, 4, 7, 5, 5, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 6) = 2883963524768196021184734040863600000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 6 = [6, 2, 2, 2, 7, 7, 5, 0, 0, 0, 6, 6, 4, 2, 2, 2, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked91 : score (Erd23Core.matrix 7 133555) = 69959882702848134571837659653952326400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root91_0, root91_1, root91_2, root91_3, root91_4, root91_5, root91_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
