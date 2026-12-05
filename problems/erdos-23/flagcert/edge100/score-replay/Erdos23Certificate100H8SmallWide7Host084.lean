import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root84_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 0) = -41445910410905074283249509619313609600 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 0 = [10, 10, 11, 8, 7, 9, 5, 9, 5, 8, 7, 9, 5, 9, 5, 8, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 1) = -28385927908161204383471467281920313600 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 1 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 5, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 2) = -28385927908161204383471467281920313600 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 2 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 5, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 3) = 26939394986793815705318368049505484800 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 3 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 1, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 4) = 26939394986793815705318368049505484800 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 1, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 5) = -49754242366696442498536842112923177600 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 5 = [7, 6, 6, 5, 6, 6, 5, 3, 3, 3, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root84_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1459) 6) = 20795782671463517758384975059817449600 := by
  have bank : codeBank (Erd23Core.matrix 7 1459) 6 = [2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked84 : score (Erd23Core.matrix 7 1459) = -73297435948872776379707575137248995200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root84_0, root84_1, root84_2, root84_3, root84_4, root84_5, root84_6]
  decide +kernel

private theorem root85_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 0) = 103737449807573171605509664080604108800 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 0 = [10, 10, 11, 11, 7, 9, 9, 9, 9, 11, 7, 9, 9, 9, 9, 11, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 1) = -50521202292189513938181251975226144000 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 1 = [10, 10, 7, 7, 11, 9, 9, 9, 9, 7, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 2) = -50521202292189513938181251975226144000 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 2 = [10, 10, 7, 7, 11, 9, 9, 9, 9, 7, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 3) = -13955499538813646125037158572746006400 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 3 = [10, 7, 6, 6, 7, 6, 6, 1, 1, 2, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 4) = -13955499538813646125037158572746006400 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 4 = [10, 7, 6, 6, 7, 6, 6, 1, 1, 2, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 5) = -45972655615826795813695917488538768000 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 5 = [7, 6, 6, 7, 6, 6, 7, 3, 5, 5, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root85_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 34227) 6) = -45972655615826795813695917488538768000 := by
  have bank : codeBank (Erd23Core.matrix 7 34227) 6 = [7, 6, 6, 7, 6, 6, 7, 3, 5, 5, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked85 : score (Erd23Core.matrix 7 34227) = -117161265086086740148318991992417728000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root85_0, root85_1, root85_2, root85_3, root85_4, root85_5, root85_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
