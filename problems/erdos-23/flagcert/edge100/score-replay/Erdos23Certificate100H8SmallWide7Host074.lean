import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root74_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 0) = -44082313908480489946156012769572656000 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 0 = [10, 11, 8, 8, 9, 5, 5, 9, 8, 3, 9, 5, 5, 9, 8, 3, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 1) = 17564051613347810559203592913402204800 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 1 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 2) = 17564051613347810559203592913402204800 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 2 = [10, 7, 5, 5, 9, 8, 8, 6, 5, 3, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 3) = 3552309761405676886315256877409334400 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 3 = [10, 6, 5, 5, 6, 5, 5, 2, 1, 0, 8, 8, 8, 4, 3, 3, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 4) = 18658240889065980537770761749231916800 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 4 = [7, 6, 9, 5, 6, 9, 5, 8, 3, 8, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 5) = -42575199080805692246195038765916755200 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 5 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 5, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root74_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16499) 6) = 67762025318682162070081059119804496000 := by
  have bank : codeBank (Erd23Core.matrix 7 16499) 6 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked74 : score (Erd23Core.matrix 7 16499) = 38443166206563258420223212037760745600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root74_0, root74_1, root74_2, root74_3, root74_4, root74_5, root74_6]
  decide +kernel

private theorem root75_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 0) = -62877810179046612662894269395486086400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 0 = [10, 11, 8, 8, 9, 5, 5, 9, 9, 3, 9, 5, 5, 9, 9, 3, 5, 5, 0, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 1) = -7044062572545523548843084507941529600 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 1 = [10, 7, 5, 5, 9, 8, 8, 6, 6, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 2) = -7044062572545523548843084507941529600 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 2 = [10, 7, 5, 5, 9, 8, 8, 6, 6, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 3) = 809813974383407889609586718960822400 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 3 = [10, 6, 5, 5, 6, 5, 5, 2, 2, 0, 8, 8, 8, 4, 4, 3, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 4) = 60449348723723174465917834330585699200 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 4 = [7, 6, 9, 9, 6, 9, 9, 8, 8, 11, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 5) = -29186001845823648004598531957780073600 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 5 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 7, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root75_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540787) 6) = -29186001845823648004598531957780073600 := by
  have bank : codeBank (Erd23Core.matrix 7 540787) 6 = [2, 2, 6, 1, 2, 6, 1, 5, 0, 7, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked75 : score (Erd23Core.matrix 7 540787) = -74078776317678373414250081277382771200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root75_0, root75_1, root75_2, root75_3, root75_4, root75_5, root75_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
