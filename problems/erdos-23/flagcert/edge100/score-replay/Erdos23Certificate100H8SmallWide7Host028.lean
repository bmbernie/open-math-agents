import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root28_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 0) = -26324331313539798499324975436715120000 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 0 = [11, 9, 9, 8, 9, 8, 9, 5, 5, 3, 8, 9, 9, 5, 3, 5, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 1) = -23385855436150051215353531535206774400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 1 = [7, 9, 6, 5, 9, 5, 6, 8, 8, 3, 3, 1, 1, 4, 3, 1, 3, 4, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 2) = -23385855436150051215353531535206774400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 2 = [7, 6, 9, 5, 5, 9, 6, 8, 3, 8, 1, 3, 1, 4, 1, 3, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 3) = -23385855436150051215353531535206774400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 3 = [7, 6, 5, 9, 5, 6, 9, 3, 8, 8, 1, 1, 3, 1, 4, 3, 1, 3, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 4) = -36418551082949003604662655331303708800 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 4 = [6, 6, 5, 5, 2, 2, 1, 1, 2, 0, 3, 4, 3, 3, 4, 3, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 5) = -36418551082949003604662655331303708800 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 6) = -36418551082949003604662655331303708800 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 6 = [2, 6, 2, 1, 6, 1, 2, 5, 5, 0, 3, 1, 1, 4, 3, 1, 3, 4, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked28 : score (Erd23Core.matrix 7 266379) = -205737550870836962959373536036246569600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root28_0, root28_1, root28_2, root28_3, root28_4, root28_5, root28_6]
  decide +kernel

private theorem root29_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 0) = -31659470978078293311895636226350780800 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 0 = [11, 9, 9, 8, 9, 8, 8, 5, 6, 3, 8, 9, 8, 5, 4, 5, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 1) = 8349886460682336694833543248596828800 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 1 = [7, 9, 6, 5, 9, 5, 5, 8, 9, 3, 3, 1, 0, 4, 5, 1, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 2) = 5871711987926435683761788885466009600 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 2 = [7, 6, 9, 5, 5, 9, 5, 8, 4, 8, 1, 3, 0, 4, 2, 3, 3, 1, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 3) = -7716566720260886982311104074197625600 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 3 = [7, 6, 5, 5, 5, 6, 5, 3, 4, 3, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 4) = 23003104290326172246150525206314886400 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 4 = [6, 6, 5, 9, 2, 2, 4, 1, 4, 3, 3, 4, 8, 3, 8, 8, 1, 3, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 5) = -55771700923821031496019591198625699200 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 1, 1, 3, 4, 3, 1, 0, 2, 3, 3, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 6) = -22416863129448383740254635855439648000 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 6 = [2, 2, 6, 1, 2, 4, 2, 4, 1, 3, 0, 5, 1, 5, 0, 5, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked29 : score (Erd23Core.matrix 7 528523) = -80339899012673650905735110014236028800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root29_0, root29_1, root29_2, root29_3, root29_4, root29_5, root29_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
