import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root52_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 0) = 174232629527622899592257889120345600 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 0 = [9, 9, 10, 9, 6, 7, 7, 5, 5, 7, 6, 5, 3, 7, 5, 5, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 1) = 49677731716664696352033964898937600 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 1 = [9, 6, 10, 9, 9, 11, 11, 8, 8, 11, 6, 9, 8, 6, 4, 9, 9, 9, 11, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 2) = -257031936586704348933631189280812800 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 2 = [6, 9, 10, 6, 9, 8, 3, 11, 8, 8, 6, 6, 2, 9, 4, 6, 9, 5, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 3) = -47846999030773005454340123351654400 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 3 = [6, 9, 7, 7, 6, 2, 1, 3, 3, 0, 9, 6, 5, 9, 9, 7, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 4) = -9811817971884401145664254752966400 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 4 = [6, 6, 2, 2, 9, 7, 5, 3, 3, 0, 9, 6, 4, 6, 6, 2, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 5) = 174232629527622899592257889120345600 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 5 = [10, 7, 5, 7, 5, 7, 5, 1, 0, 0, 9, 9, 9, 6, 7, 5, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root52_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72467) 6) = 36100462374625134208969194443510400 := by
  have bank : codeBank (Erd23Core.matrix 7 72467) 6 = [6, 7, 5, 7, 1, 2, 2, 1, 0, 0, 5, 4, 6, 6, 7, 5, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked52 : score (Erd23Core.matrix 7 72467) = 119552699557173874211883370197705600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root52_0, root52_1, root52_2, root52_3, root52_4, root52_5, root52_6]
  decide +kernel

private theorem root53_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 0) = 258358997525272315043103527401267200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 0 = [9, 9, 10, 10, 6, 7, 7, 5, 5, 7, 6, 5, 5, 7, 7, 7, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 1) = -843083174144056397508007259867366400 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 1 = [9, 6, 10, 10, 9, 11, 11, 8, 8, 11, 6, 9, 9, 6, 6, 10, 9, 9, 11, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 2) = -843083174144056397508007259867366400 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 2 = [6, 9, 10, 10, 9, 8, 8, 11, 11, 11, 6, 6, 6, 9, 9, 10, 9, 9, 8, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 3) = -34899926078969698710508643307686400 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 3 = [6, 9, 7, 7, 6, 2, 2, 3, 3, 0, 9, 6, 6, 9, 9, 7, 6, 6, 2, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 4) = -34899926078969698710508643307686400 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 4 = [6, 6, 2, 2, 9, 7, 7, 3, 3, 0, 9, 6, 6, 6, 6, 2, 9, 9, 7, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 5) = 258358997525272315043103527401267200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 5 = [10, 7, 5, 7, 5, 7, 7, 1, 0, 0, 9, 9, 10, 6, 7, 5, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root53_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203539) 6) = 258358997525272315043103527401267200 := by
  have bank : codeBank (Erd23Core.matrix 7 203539) 6 = [10, 7, 5, 7, 5, 7, 7, 1, 0, 0, 9, 9, 10, 6, 7, 5, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked53 : score (Erd23Core.matrix 7 203539) = -980889207870235247307721224146304000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root53_0, root53_1, root53_2, root53_3, root53_4, root53_5, root53_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
