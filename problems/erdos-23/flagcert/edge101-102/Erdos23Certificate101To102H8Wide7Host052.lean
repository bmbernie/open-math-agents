import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root52_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 0) = 1443264875598335104523424758572800 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 0 = [9, 9, 10, 9, 6, 7, 7, 5, 5, 7, 6, 5, 3, 7, 5, 5, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 1) = 3124923589367325246773561623488000 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 1 = [9, 6, 10, 9, 9, 11, 11, 8, 8, 11, 6, 9, 8, 6, 4, 9, 9, 9, 11, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 2) = 1452280757343899231095765637788800 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 2 = [6, 9, 10, 6, 9, 8, 3, 11, 8, 8, 6, 6, 2, 9, 4, 6, 9, 5, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 3) = -4937370823279874903601368969308800 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 3 = [6, 9, 7, 7, 6, 2, 1, 3, 3, 0, 9, 6, 5, 9, 9, 7, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 4) = -2486655463640991141018778617744000 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 4 = [6, 6, 2, 2, 9, 7, 5, 3, 3, 0, 9, 6, 4, 6, 6, 2, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 5) = 1443264875598335104523424758572800 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 5 = [10, 7, 5, 7, 5, 7, 5, 1, 0, 0, 9, 9, 9, 6, 7, 5, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 6) = -3128813483910895576427830171142400 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 6 = [6, 7, 5, 7, 1, 2, 2, 1, 0, 0, 5, 4, 6, 6, 7, 5, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked52 : score (Erd23Core.matrix 7 72467) = -3089105672923866934131800979772800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root52_0, root52_1, root52_2, root52_3, root52_4, root52_5, root52_6]
  decide +kernel

private theorem root53_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 0) = 5407658101278412915622113742515200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 0 = [9, 9, 10, 10, 6, 7, 7, 5, 5, 7, 6, 5, 5, 7, 7, 7, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 1) = -1201602665882970754384886168140800 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 1 = [9, 6, 10, 10, 9, 11, 11, 8, 8, 11, 6, 9, 9, 6, 6, 10, 9, 9, 11, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 2) = -1201602665882970754384886168140800 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 2 = [6, 9, 10, 10, 9, 8, 8, 11, 11, 11, 6, 6, 6, 9, 9, 10, 9, 9, 8, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 3) = -5083723483730805654997576203945600 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 3 = [6, 9, 7, 7, 6, 2, 2, 3, 3, 0, 9, 6, 6, 9, 9, 7, 6, 6, 2, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 4) = -5083723483730805654997576203945600 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 4 = [6, 6, 2, 2, 9, 7, 7, 3, 3, 0, 9, 6, 6, 6, 6, 2, 9, 9, 7, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 5) = 5407658101278412915622113742515200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 5 = [10, 7, 5, 7, 5, 7, 7, 1, 0, 0, 9, 9, 10, 6, 7, 5, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 6) = 5407658101278412915622113742515200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 6 = [10, 7, 5, 7, 5, 7, 7, 1, 0, 0, 9, 9, 10, 6, 7, 5, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked53 : score (Erd23Core.matrix 7 203539) = 3652322004607685928101416483372800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root53_0, root53_1, root53_2, root53_3, root53_4, root53_5, root53_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
