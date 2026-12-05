import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root76_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 0) = -8725120628031061123572350811515721600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 0 = [10, 11, 8, 8, 9, 5, 5, 9, 8, 4, 9, 5, 5, 9, 8, 4, 5, 3, 1, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 1) = 5722367851320248744621850745924531200 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 1 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 4, 5, 5, 5, 1, 0, 1, 4, 3, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 2) = 5722367851320248744621850745924531200 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 2 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 4, 5, 5, 5, 1, 0, 1, 4, 3, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 3) = -41808209986945541619952269750540403200 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 3 = [10, 6, 5, 5, 6, 5, 5, 2, 1, 1, 8, 8, 8, 4, 3, 4, 4, 3, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 4) = -9226728853914949815054441757997433600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 4 = [7, 6, 9, 5, 6, 9, 5, 8, 3, 9, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 5) = 38547957606720533390971695833665113600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 5 = [2, 2, 6, 4, 2, 6, 4, 5, 3, 9, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root76_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065075) 6) = -26355301574590870603693377901249708800 := by
  have bank : codeBank (Erd23Core.matrix 7 1065075) 6 = [2, 2, 2, 4, 2, 2, 4, 1, 3, 6, 2, 0, 3, 1, 4, 5, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked76 : score (Erd23Core.matrix 7 1065075) = -36122667734121392282057042895789091200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root76_0, root76_1, root76_2, root76_3, root76_4, root76_5, root76_6]
  decide +kernel

private theorem root77_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 0) = -35456291811212728648032231277134124800 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 0 = [10, 11, 9, 8, 9, 7, 5, 10, 8, 5, 9, 5, 5, 9, 8, 3, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 1) = -35456291811212728648032231277134124800 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 1 = [10, 7, 9, 5, 9, 11, 8, 10, 5, 8, 5, 9, 5, 5, 0, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 2) = -5920518194979965376244565841253209600 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 2 = [10, 7, 6, 5, 9, 8, 8, 6, 5, 3, 5, 6, 5, 2, 0, 1, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 3) = -5920518194979965376244565841253209600 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 3 = [10, 6, 7, 5, 6, 5, 5, 2, 1, 0, 8, 9, 8, 6, 3, 5, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 4) = -5920518194979965376244565841253209600 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 4 = [7, 6, 10, 5, 6, 9, 5, 8, 3, 8, 2, 5, 0, 6, 1, 5, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 5) = -5920518194979965376244565841253209600 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 5 = [6, 7, 10, 5, 2, 6, 1, 5, 0, 5, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root77_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 18547) 6) = 61551055505038031764223568503258131200 := by
  have bank : codeBank (Erd23Core.matrix 7 18547) 6 = [2, 2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked77 : score (Erd23Core.matrix 7 18547) = -33043600897307287036819157416022956800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root77_0, root77_1, root77_2, root77_3, root77_4, root77_5, root77_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
