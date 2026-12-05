import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root72_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 0) = -2682616279756337002498032730656000 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 0 = [10, 11, 8, 8, 9, 6, 5, 8, 8, 3, 9, 6, 5, 8, 8, 3, 4, 3, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 1) = 3137616746755162751594299560652800 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 1 = [10, 7, 5, 5, 9, 9, 8, 5, 5, 3, 5, 7, 5, 0, 0, 0, 5, 3, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 2) = 3137616746755162751594299560652800 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 2 = [10, 7, 5, 5, 9, 9, 8, 5, 5, 3, 5, 7, 5, 0, 0, 0, 5, 3, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 3) = -2682616279756337002498032730656000 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 3 = [10, 6, 9, 5, 6, 9, 5, 4, 1, 3, 8, 11, 8, 8, 3, 8, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 4) = 1554857723582049476753880763939200 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 4 = [7, 6, 5, 5, 6, 5, 5, 4, 3, 3, 2, 0, 0, 2, 1, 0, 2, 1, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 5) = 1554857723582049476753880763939200 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 5 = [2, 6, 2, 1, 6, 2, 1, 4, 3, 1, 7, 0, 0, 5, 5, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root72_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8307) 6) = 1718552043071150512871227352601600 := by
  have bank : codeBank (Erd23Core.matrix 7 8307) 6 = [2, 2, 2, 1, 2, 2, 1, 1, 1, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked72 : score (Erd23Core.matrix 7 8307) = 5738268424232900964571522540473600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root72_0, root72_1, root72_2, root72_3, root72_4, root72_5, root72_6]
  decide +kernel

private theorem root73_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 0) = -1708079206865923614335541458745600 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 0 = [10, 11, 8, 8, 9, 6, 5, 8, 9, 3, 9, 6, 5, 8, 9, 3, 4, 5, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 1) = 1613221467706677098114834064768000 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 1 = [10, 7, 5, 5, 9, 9, 8, 5, 6, 3, 5, 7, 5, 0, 1, 0, 5, 4, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 2) = 1613221467706677098114834064768000 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 2 = [10, 7, 5, 5, 9, 9, 8, 5, 6, 3, 5, 7, 5, 0, 1, 0, 5, 4, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 3) = -2439970449367004855386444539734400 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 3 = [10, 6, 9, 5, 6, 9, 5, 4, 2, 3, 8, 11, 8, 8, 4, 8, 8, 4, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 4) = -1706867307297344262211542117763200 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 4 = [7, 6, 5, 9, 6, 5, 9, 4, 8, 8, 2, 0, 3, 2, 4, 3, 2, 4, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 5) = -2391068888970303420161377001107200 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 5 = [2, 6, 2, 1, 6, 2, 1, 4, 3, 2, 7, 0, 0, 5, 5, 1, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root73_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532595) 6) = -2122244023405553089257869225510400 := by
  have bank : codeBank (Erd23Core.matrix 7 532595) 6 = [2, 2, 6, 1, 2, 6, 1, 5, 1, 5, 2, 3, 0, 4, 2, 3, 4, 2, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked73 : score (Erd23Core.matrix 7 532595) = -7141786940492775045123106213324800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root73_0, root73_1, root73_2, root73_3, root73_4, root73_5, root73_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
