import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root80_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 0) = 11678052741761169772428796343345347200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 0 = [10, 11, 9, 10, 9, 7, 7, 10, 9, 7, 9, 5, 7, 9, 9, 5, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 1) = 40064310376115985015029207061416265600 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 1 = [10, 7, 9, 10, 9, 11, 11, 10, 9, 11, 5, 9, 10, 5, 5, 9, 9, 8, 11, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 2) = -36097502499531956244899123247862339200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 2 = [10, 7, 6, 10, 9, 8, 11, 6, 9, 8, 5, 6, 10, 2, 5, 6, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 3) = -4243893698801892505304386675107561600 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 3 = [10, 6, 7, 7, 6, 5, 7, 2, 1, 0, 8, 9, 10, 6, 5, 7, 4, 5, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 4) = 15558925899373086137986514230580016000 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 4 = [7, 6, 10, 6, 6, 9, 6, 8, 3, 8, 2, 5, 2, 6, 2, 6, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 5) = 8468404635309258443093970867416275200 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 5 = [6, 7, 10, 7, 2, 6, 2, 5, 0, 5, 6, 8, 6, 9, 7, 9, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root80_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 215155) 6) = -4243893698801892505304386675107561600 := by
  have bank : codeBank (Erd23Core.matrix 7 215155) 6 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 2, 10, 8, 9, 5, 7, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked80 : score (Erd23Core.matrix 7 215155) = 31184403755423758113030591904680441600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root80_0, root80_1, root80_2, root80_3, root80_4, root80_5, root80_6]
  decide +kernel

private theorem root81_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 0) = -35506393842831885724639910506309440000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 0 = [10, 11, 9, 9, 9, 7, 5, 10, 9, 5, 9, 5, 7, 9, 10, 5, 5, 5, 0, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 1) = -11650584409981480594799102445222096000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 1 = [10, 7, 9, 6, 9, 11, 8, 10, 6, 8, 5, 9, 6, 5, 2, 4, 9, 4, 8, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 2) = -11650584409981480594799102445222096000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 2 = [10, 7, 6, 9, 9, 8, 11, 6, 10, 8, 5, 6, 9, 2, 5, 4, 4, 9, 8, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 3) = -16504890418282153488384796932837456000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 3 = [10, 6, 7, 5, 6, 5, 7, 2, 2, 0, 8, 9, 9, 6, 4, 5, 4, 6, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 4) = -11650584409981480594799102445222096000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 4 = [7, 6, 10, 9, 6, 9, 10, 8, 8, 11, 2, 5, 5, 6, 4, 9, 4, 6, 9, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 5) = -16504890418282153488384796932837456000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 5 = [6, 7, 10, 5, 2, 6, 2, 5, 0, 7, 6, 8, 4, 9, 5, 9, 4, 2, 6, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root81_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 673907) 6) = -16504890418282153488384796932837456000 := by
  have bank : codeBank (Erd23Core.matrix 7 673907) 6 = [6, 2, 6, 2, 7, 10, 5, 5, 0, 7, 6, 8, 4, 4, 2, 6, 9, 5, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked81 : score (Erd23Core.matrix 7 673907) = -119972818327622787974191608640488096000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root81_0, root81_1, root81_2, root81_3, root81_4, root81_5, root81_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
