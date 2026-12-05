import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root16_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 0) = 171170438306799103200307783981661184000 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 0 = [11, 11, 8, 8, 11, 8, 8, 8, 8, 3, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 1) = -13722772189376333849791617747777283200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 1 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 2) = -13722772189376333849791617747777283200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 2 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 3) = -13722772189376333849791617747777283200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 3 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 4) = -13722772189376333849791617747777283200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 4 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 5) = 2027639367622163785446244523148883200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 5 = [2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 6) = 2027639367622163785446244523148883200 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 6 = [2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked16 : score (Erd23Core.matrix 7 75) = 120334628284538095372033802036849817600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root16_0, root16_1, root16_2, root16_3, root16_4, root16_5, root16_6]
  decide +kernel

private theorem root17_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 0) = -70896788176897737523016805489369984000 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 0 = [11, 11, 11, 8, 11, 11, 8, 11, 8, 8, 11, 11, 8, 11, 8, 8, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 1) = -9258022027555897735236469717601625600 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 1 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 2) = -9258022027555897735236469717601625600 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 2 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 3) = -9258022027555897735236469717601625600 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 3 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 4) = -9258022027555897735236469717601625600 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 4 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 5) = -9258022027555897735236469717601625600 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 5 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 6) = 16418356717275344443751729672211360000 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 6 = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked17 : score (Erd23Core.matrix 7 1099) = -100768541597401881755447424405166752000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root17_0, root17_1, root17_2, root17_3, root17_4, root17_5, root17_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
