import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root24_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 0) = -4748165534843027854764154122067200 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 0 = [11, 9, 8, 8, 9, 8, 8, 5, 5, 3, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 1) = 3786806243735069244085406843078400 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 1 = [7, 9, 5, 5, 9, 5, 5, 8, 8, 3, 3, 0, 0, 3, 3, 0, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 2) = -630099759016740047978005939814400 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 2 = [7, 6, 5, 5, 5, 5, 5, 3, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 3) = -630099759016740047978005939814400 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 3 = [7, 6, 5, 5, 5, 5, 5, 3, 3, 3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 4) = 817539486997432162045076617392000 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 4 = [6, 6, 5, 5, 2, 1, 1, 1, 1, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 5) = 267900350312682527550317723577600 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 5 = [2, 2, 2, 1, 2, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root24_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 139) 6) = 267900350312682527550317723577600 := by
  have bank : codeBank (Erd23Core.matrix 7 139) 6 = [2, 2, 2, 1, 2, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked24 : score (Erd23Core.matrix 7 139) = -868218621518641489489047094070400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root24_0, root24_1, root24_2, root24_3, root24_4, root24_5, root24_6]
  decide +kernel

private theorem root25_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 0) = -4829555497467951924487086651840000 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 0 = [11, 9, 9, 8, 9, 9, 8, 7, 5, 5, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 1) = -4829555497467951924487086651840000 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 1 = [7, 9, 9, 5, 9, 9, 5, 11, 8, 8, 3, 3, 0, 8, 3, 3, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 2) = 1998447587269527219566441272387200 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 2 = [7, 6, 6, 5, 5, 5, 5, 3, 3, 3, 1, 1, 0, 2, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 3) = 1998447587269527219566441272387200 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 3 = [7, 6, 6, 5, 5, 5, 5, 3, 3, 3, 1, 1, 0, 2, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 4) = 1998447587269527219566441272387200 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 4 = [6, 6, 7, 5, 2, 1, 1, 1, 1, 0, 3, 5, 3, 5, 3, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 5) = 1998447587269527219566441272387200 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 5 = [6, 6, 7, 5, 2, 1, 1, 1, 1, 0, 3, 5, 3, 5, 3, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root25_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2187) 6) = 1950759069044165022411606139948800 := by
  have bank : codeBank (Erd23Core.matrix 7 2187) 6 = [2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked25 : score (Erd23Core.matrix 7 2187) = 285438423186370051703197925817600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root25_0, root25_1, root25_2, root25_3, root25_4, root25_5, root25_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
