import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root88_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 0) = -3355929750991756730389517077804800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 0 = [10, 10, 11, 8, 7, 9, 5, 9, 5, 9, 7, 9, 5, 9, 5, 9, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 1) = -5526666456756640340572587527136000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 1 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 2) = -5526666456756640340572587527136000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 2 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 3) = 6392325850590006333386492335977600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 3 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 4) = 6392325850590006333386492335977600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 5) = 1095033776688490762444603995820800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 5 = [7, 6, 6, 9, 6, 6, 9, 3, 8, 8, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 6) = -7177098387490203305708105156841600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 6 = [2, 2, 2, 6, 2, 2, 6, 0, 5, 5, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked88 : score (Erd23Core.matrix 7 1050035) = -7706675574126737288025208621142400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root88_0, root88_1, root88_2, root88_3, root88_4, root88_5, root88_6]
  decide +kernel

private theorem root89_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 0) = 1642688313603565578600783358425600 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 0 = [10, 10, 9, 8, 7, 7, 5, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 1) = 5056408531534681582156133414668800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 1 = [10, 10, 9, 5, 11, 11, 8, 11, 8, 8, 10, 9, 5, 9, 5, 3, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 2) = 1364357569633598972591373170880000 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 2 = [10, 10, 6, 5, 11, 8, 8, 8, 8, 3, 10, 6, 5, 6, 5, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 3) = 1642688313603565578600783358425600 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 3 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 4) = 1642688313603565578600783358425600 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 4 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 5) = 3002721720039931138076096351913600 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 5 = [6, 7, 7, 5, 2, 2, 1, 0, 0, 0, 6, 6, 3, 7, 5, 5, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 6) = 2885654073853166811141217599820800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 6 = [2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked89 : score (Erd23Core.matrix 7 2483) = 17237206835872075239767170612560000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root89_0, root89_1, root89_2, root89_3, root89_4, root89_5, root89_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
