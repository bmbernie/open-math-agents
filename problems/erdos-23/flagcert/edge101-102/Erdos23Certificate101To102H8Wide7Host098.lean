import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root98_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 0) = -1183162154866300890703494120787200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 0 = [10, 10, 11, 8, 7, 10, 5, 9, 5, 8, 7, 10, 5, 9, 5, 8, 5, 0, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 1) = -1183162154866300890703494120787200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 1 = [10, 10, 7, 5, 11, 10, 8, 9, 8, 5, 10, 7, 5, 5, 5, 0, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 2) = -1183162154866300890703494120787200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 2 = [10, 10, 7, 5, 11, 10, 8, 9, 8, 5, 10, 7, 5, 5, 5, 0, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 3) = -1183162154866300890703494120787200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 3 = [10, 7, 10, 5, 7, 10, 5, 5, 0, 5, 10, 11, 8, 9, 5, 8, 9, 5, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 4) = 98817625802550178757090524867200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 4 = [10, 7, 6, 5, 7, 6, 5, 2, 0, 1, 10, 8, 8, 6, 5, 3, 6, 5, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 5) = 98817625802550178757090524867200 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 5 = [7, 10, 6, 5, 10, 6, 5, 8, 8, 3, 7, 2, 0, 6, 5, 1, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root98_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 9651) 6) = 5050550366324442445509328455878400 := by
  have bank : codeBank (Erd23Core.matrix 7 9651) 6 = [2, 2, 2, 2, 2, 2, 2, 0, 2, 1, 2, 2, 0, 2, 2, 1, 2, 2, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked98 : score (Erd23Core.matrix 7 9651) = 515536998464339240209533022464000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root98_0, root98_1, root98_2, root98_3, root98_4, root98_5, root98_6]
  decide +kernel

private theorem root99_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 0) = 1660303130098262418319011842304000 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 0 = [10, 10, 11, 11, 7, 10, 9, 9, 9, 11, 7, 10, 9, 9, 9, 11, 5, 3, 9, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 1) = -1131996392962800307130806336857600 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 1 = [10, 10, 7, 7, 11, 10, 9, 9, 9, 7, 10, 7, 5, 5, 5, 0, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 2) = -1131996392962800307130806336857600 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 2 = [10, 10, 7, 7, 11, 10, 9, 9, 9, 7, 10, 7, 5, 5, 5, 0, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 3) = 631708117842340428472739559110400 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 3 = [10, 7, 10, 6, 7, 10, 6, 5, 1, 6, 10, 11, 8, 9, 5, 8, 9, 5, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 4) = 4359150008846556672039518623334400 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 4 = [10, 7, 6, 6, 7, 6, 6, 2, 1, 2, 10, 8, 8, 6, 5, 3, 6, 5, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 5) = -1572641005441083470433759102192000 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 5 = [7, 10, 6, 7, 10, 6, 7, 8, 9, 5, 7, 2, 0, 6, 5, 1, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root99_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 42419) 6) = -2122704508054656858631479477158400 := by
  have bank : codeBank (Erd23Core.matrix 7 42419) 6 = [7, 6, 6, 7, 6, 6, 7, 3, 6, 5, 2, 2, 0, 2, 2, 1, 2, 2, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked99 : score (Erd23Core.matrix 7 42419) = 691822957365818575504418771683200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root99_0, root99_1, root99_2, root99_3, root99_4, root99_5, root99_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
