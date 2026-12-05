import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root14_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 0) = 89566140423308551846249671654681600 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 0 = [8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 1) = -197015589243197350486001862074323200 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 1 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 2) = -197015589243197350486001862074323200 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 2 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 3) = 21519305072674881763625796779856000 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 3 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 4) = 21519305072674881763625796779856000 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 4 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 5) = 21519305072674881763625796779856000 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 5 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 6) = 21519305072674881763625796779856000 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 6 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked14 : score (Erd23Core.matrix 7 3) = -218387817772386622071250865374540800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root14_0, root14_1, root14_2, root14_3, root14_4, root14_5, root14_6]
  decide +kernel

private theorem root15_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 0) = 594309828406571912808710776604534400 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 0 = [11, 8, 8, 8, 8, 8, 8, 3, 3, 3, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 1) = -63306779212578211435498046257584000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 1 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 2) = -63306779212578211435498046257584000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 2 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 3) = -63306779212578211435498046257584000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 3 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 4) = -59092224672777747135913702329609600 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 4 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 5) = -59092224672777747135913702329609600 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 5 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 6) = -59092224672777747135913702329609600 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 6 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked15 : score (Erd23Core.matrix 7 11) = 227112816750504037094475530842953600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root15_0, root15_1, root15_2, root15_3, root15_4, root15_5, root15_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
