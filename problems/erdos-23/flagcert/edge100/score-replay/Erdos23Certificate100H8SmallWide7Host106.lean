import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root106_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 0) = 115675359554246237119427420227229107200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 0 = [10, 10, 11, 11, 7, 10, 10, 10, 10, 11, 7, 10, 10, 10, 10, 11, 7, 7, 10, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 1) = -45245535596382195376390076804992915200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 1 = [10, 10, 7, 7, 11, 10, 10, 10, 10, 7, 10, 7, 7, 7, 7, 0, 10, 10, 7, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 2) = -45245535596382195376390076804992915200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 2 = [10, 10, 7, 7, 11, 10, 10, 10, 10, 7, 10, 7, 7, 7, 7, 0, 10, 10, 7, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 3) = 115675359554246237119427420227229107200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 3 = [10, 7, 10, 10, 7, 10, 10, 7, 7, 10, 10, 11, 11, 10, 10, 11, 10, 10, 11, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 4) = 115675359554246237119427420227229107200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 4 = [10, 7, 10, 10, 7, 10, 10, 7, 7, 10, 10, 11, 11, 10, 10, 11, 10, 10, 11, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 5) = -45245535596382195376390076804992915200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 5 = [7, 10, 10, 7, 10, 10, 7, 11, 10, 10, 7, 7, 0, 10, 7, 7, 10, 7, 7, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root106_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 845235) 6) = -45245535596382195376390076804992915200 := by
  have bank : codeBank (Erd23Core.matrix 7 845235) 6 = [7, 10, 10, 7, 10, 10, 7, 11, 10, 10, 7, 7, 0, 10, 7, 7, 10, 7, 7, 10] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked106 : score (Erd23Core.matrix 7 845235) = 166043936277209929852721953461715660800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root106_0, root106_1, root106_2, root106_3, root106_4, root106_5, root106_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
