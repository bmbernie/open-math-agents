import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root74_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 0) = -151749945189400089488640668969846400 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 0 = [10, 11, 8, 8, 9, 5, 5, 9, 8, 3, 9, 5, 5, 9, 8, 3, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 1) = 53698880151753849397724216539939200 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 1 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 2) = 53698880151753849397724216539939200 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 2 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 3) = 58246228519204319938524188346307200 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 3 = [10, 6, 5, 5, 6, 5, 5, 2, 1, 0, 8, 8, 8, 4, 3, 3, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 4) = -84492776015270172952576402633574400 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 4 = [7, 6, 9, 5, 6, 9, 5, 8, 3, 8, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 5) = -65358962259450671575576297754438400 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 5 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 5, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 6) = 68694443476662331692273549203625600 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 6 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked74 : score (Erd23Core.matrix 7 16499) = -67263251164746583590547198728048000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root74_0, root74_1, root74_2, root74_3, root74_4, root74_5, root74_6]
  decide +kernel

private theorem root75_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 0) = -293230027138331994701448772591200000 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 0 = [10, 11, 8, 8, 9, 5, 5, 9, 9, 3, 9, 5, 5, 9, 9, 3, 5, 5, 0, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 1) = 96585219504575628313029756266592000 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 1 = [10, 7, 5, 5, 9, 8, 8, 6, 6, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 2) = 96585219504575628313029756266592000 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 2 = [10, 7, 5, 5, 9, 8, 8, 6, 6, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 3) = -49541849628461870906555383999190400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 3 = [10, 6, 5, 5, 6, 5, 5, 2, 2, 0, 8, 8, 8, 4, 4, 3, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 4) = 577604163621703290235186777447478400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 4 = [7, 6, 9, 9, 6, 9, 9, 8, 8, 11, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 5) = -78191019450904088386531229321750400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 5 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 7, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 6) = -78191019450904088386531229321750400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 6 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 7, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked75 : score (Erd23Core.matrix 7 540787) = 271620686962252504480179674746771200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root75_0, root75_1, root75_2, root75_3, root75_4, root75_5, root75_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
