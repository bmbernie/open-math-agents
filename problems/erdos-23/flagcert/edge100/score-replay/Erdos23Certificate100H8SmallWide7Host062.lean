import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root62_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 0) = -33489988613017803166456836486281059200 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 0 = [10, 11, 8, 8, 9, 5, 5, 8, 8, 3, 9, 5, 5, 8, 8, 3, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 1) = 9456036968753101415394641879030102400 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 1 = [10, 7, 5, 5, 9, 8, 8, 5, 5, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 2) = 9456036968753101415394641879030102400 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 2 = [10, 7, 5, 5, 9, 8, 8, 5, 5, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 3) = -19380048652159123419250188954550502400 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 3 = [10, 6, 5, 5, 6, 5, 5, 1, 1, 0, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 4) = 23386694156574141639116934528509721600 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 4 = [7, 6, 5, 5, 6, 5, 5, 3, 3, 3, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 5) = 60623382514752968221847408128502400000 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 5 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 6) = 60623382514752968221847408128502400000 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 6 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked62 : score (Erd23Core.matrix 7 115) = 110675495858409354327894009102743164800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root62_0, root62_1, root62_2, root62_3, root62_4, root62_5, root62_6]
  decide +kernel

private theorem root63_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 0) = -12661947818410324420375158854092377600 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 8, 8, 9, 9, 5, 11, 8, 8, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 1) = 31478184042521961257367308165635862400 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 5, 5, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 2) = 31478184042521961257367308165635862400 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 5, 5, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 3) = -604782418261151248134383924218569600 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 1, 1, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 4) = -1911362811099701698413961191188236800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 4 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 5, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 5) = -1911362811099701698413961191188236800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 5, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 6) = 12551180145009635694114259193268892800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 6 = [2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked63 : score (Erd23Core.matrix 7 1139) = 58418092371182679143511410363853196800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root63_0, root63_1, root63_2, root63_3, root63_4, root63_5, root63_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
