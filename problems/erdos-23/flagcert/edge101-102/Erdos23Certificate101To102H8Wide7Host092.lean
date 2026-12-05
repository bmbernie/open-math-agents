import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root92_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 0) = 4055377917808274792019277741056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 0 = [10, 10, 9, 8, 7, 7, 5, 7, 5, 6, 7, 5, 5, 5, 5, 4, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 1) = 4441328348825640229341144735744000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 1 = [10, 10, 9, 5, 11, 11, 8, 11, 8, 9, 10, 9, 5, 9, 5, 5, 11, 8, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 2) = -2231250032084442490525656730262400 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 2 = [10, 10, 6, 5, 11, 8, 8, 8, 8, 4, 10, 6, 5, 6, 5, 2, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 3) = 4055377917808274792019277741056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 3 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 1, 10, 9, 8, 7, 5, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 4) = 4055377917808274792019277741056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 4 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 1, 10, 9, 8, 7, 5, 6, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 5) = 2456765381070521775978418446998400 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 5 = [6, 7, 7, 9, 2, 2, 4, 0, 3, 3, 6, 6, 8, 7, 9, 9, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root92_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1051059) 6) = -7271639351922263752803426284304000 := by
  have bank : codeBank (Erd23Core.matrix 7 1051059) 6 = [2, 2, 2, 6, 2, 2, 4, 0, 3, 3, 2, 2, 5, 2, 6, 6, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked92 : score (Erd23Core.matrix 7 1051059) = 9561338099314280138048313391344000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root92_0, root92_1, root92_2, root92_3, root92_4, root92_5, root92_6]
  decide +kernel

private theorem root93_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 0) = -5681123931437894232620143567027200 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 0 = [10, 10, 10, 8, 7, 7, 5, 7, 5, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 1) = 4560519362759937919227640540262400 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 1 = [10, 10, 10, 5, 11, 11, 8, 11, 8, 8, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 2) = 4560519362759937919227640540262400 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 2 = [10, 10, 10, 5, 11, 11, 8, 11, 8, 8, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 3) = -5681123931437894232620143567027200 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 3 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 4) = -5681123931437894232620143567027200 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 4 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 5) = -5681123931437894232620143567027200 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 5 = [10, 7, 7, 5, 7, 7, 5, 0, 0, 0, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root93_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6579) 6) = 6434211472887893292283595782118400 := by
  have bank : codeBank (Erd23Core.matrix 7 6579) 6 = [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked93 : score (Erd23Core.matrix 7 6579) = -7169245527343807799741697405465600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root93_0, root93_1, root93_2, root93_3, root93_4, root93_5, root93_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
