import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root94_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 0) = 52156912526993332311847262827141737600 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 0 = [10, 10, 10, 11, 7, 7, 9, 7, 9, 9, 7, 7, 9, 7, 9, 9, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 1) = -10440229495437706056282244882035331200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 1 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 2) = -10440229495437706056282244882035331200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 2 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 3) = -18808416939559695943199349214182412800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 3 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 4) = -18808416939559695943199349214182412800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 4 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 5) = -18808416939559695943199349214182412800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 5 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 6) = -9587276568988857826809400017822067200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 6 = [7, 6, 6, 6, 6, 6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked94 : score (Erd23Core.matrix 7 39347) = -34736073851550025457124674597298230400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root94_0, root94_1, root94_2, root94_3, root94_4, root94_5, root94_6]
  decide +kernel

private theorem root95_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 0) = 13041295596217156805485953222847305600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 0 = [10, 10, 10, 9, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 1) = 5742776915873204771593574831004364800 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 1 = [10, 10, 10, 9, 11, 11, 11, 11, 11, 11, 10, 10, 9, 10, 9, 9, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 2) = 63089419413223803655016853617871129600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 2 = [10, 10, 10, 6, 11, 11, 8, 11, 8, 8, 10, 10, 6, 10, 6, 6, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 3) = 13041295596217156805485953222847305600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 3 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 4) = 13041295596217156805485953222847305600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 4 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 5) = 13041295596217156805485953222847305600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 5 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 6) = 2588269694272715416634721690087571200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 6 = [6, 7, 7, 7, 2, 2, 2, 0, 0, 0, 6, 6, 6, 7, 7, 7, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked95 : score (Erd23Core.matrix 7 72115) = 123585648408238351065188963030352288000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root95_0, root95_1, root95_2, root95_3, root95_4, root95_5, root95_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
