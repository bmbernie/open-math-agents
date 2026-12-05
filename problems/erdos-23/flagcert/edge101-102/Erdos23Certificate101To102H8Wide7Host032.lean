import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root32_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 0) = -4291932980920635138238917988636800 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 0 = [11, 9, 8, 8, 9, 8, 8, 6, 5, 4, 8, 8, 8, 4, 3, 4, 4, 3, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 1) = 4262125730154974295776392023763200 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 1 = [7, 9, 5, 5, 9, 5, 5, 9, 8, 4, 3, 0, 0, 5, 3, 1, 5, 3, 1, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 2) = -553557407625989799427268131104000 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 2 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 4, 1, 0, 0, 2, 1, 1, 1, 0, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 3) = -553557407625989799427268131104000 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 3 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 4, 1, 0, 0, 2, 1, 1, 1, 0, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 4) = 1231922025741822656033468165212800 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 4 = [6, 6, 9, 5, 2, 4, 1, 4, 1, 5, 3, 8, 3, 8, 3, 9, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 5) = 774002750897383817268354434985600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 5 = [2, 2, 6, 4, 2, 4, 4, 4, 4, 8, 0, 5, 3, 5, 3, 9, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 6) = 1048598718314555373093300296678400 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 6 = [2, 2, 2, 4, 2, 1, 4, 1, 4, 5, 0, 1, 3, 1, 3, 6, 0, 3, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked32 : score (Erd23Core.matrix 7 1065099) = 1917601428936121405078060669795200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root32_0, root32_1, root32_2, root32_3, root32_4, root32_5, root32_6]
  decide +kernel

private theorem root33_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 0) = 5778109464852632651976943520409600 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 0 = [9, 8, 8, 8, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 1) = 5778109464852632651976943520409600 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 1 = [9, 5, 5, 5, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 2) = -1077886123961638309440677564486400 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 2 = [6, 5, 5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 3) = -1077886123961638309440677564486400 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 3 = [6, 5, 5, 5, 1, 1, 1, 0, 0, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 4) = 360280193875896927235164470092800 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 4 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 5) = 360280193875896927235164470092800 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 5 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 6) = 360280193875896927235164470092800 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 6 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked33 : score (Erd23Core.matrix 7 19) = 10481287263409679466778025322124800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root33_0, root33_1, root33_2, root33_3, root33_4, root33_5, root33_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
