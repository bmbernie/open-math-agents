import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root0_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 0) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 1) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 2) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 3) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 4) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 5) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root0_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 0) 6) = 411880911276880003750627638426624000 := by
  have bank : codeBank (Erd23Core.matrix 7 0) 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked0 : score (Erd23Core.matrix 7 0) = 2883166378938160026254393468986368000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root0_0, root0_1, root0_2, root0_3, root0_4, root0_5, root0_6]
  decide +kernel

private theorem root1_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 0) = -311435542354907217096299515732128000 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 0 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 1) = -311435542354907217096299515732128000 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 1 = [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 2) = 168912989530069169787755775170918400 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 2 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 3) = 168912989530069169787755775170918400 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 3 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 4) = 168912989530069169787755775170918400 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 4 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 5) = 168912989530069169787755775170918400 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 5 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root1_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1) 6) = 168912989530069169787755775170918400 := by
  have bank : codeBank (Erd23Core.matrix 7 1) 6 = [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked1 : score (Erd23Core.matrix 7 1) = 221693862940531414746179844390336000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root1_0, root1_1, root1_2, root1_3, root1_4, root1_5, root1_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
