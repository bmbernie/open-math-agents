import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root18_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 0) = 113838339300978557831223889744128000000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 0 = [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 1) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 1 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 2) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 2 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 3) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 3 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 4) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 4 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 5) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 5 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 6) = 6282915636461749032000925721827008000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 6 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked18 : score (Erd23Core.matrix 7 33867) = 151535833119749052023229444075090048000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root18_0, root18_1, root18_2, root18_3, root18_4, root18_5, root18_6]
  decide +kernel

private theorem root19_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 0) = -70722190127985767844740520611463705600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 0 = [11, 11, 11, 9, 11, 11, 9, 11, 9, 9, 11, 11, 8, 11, 8, 8, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 1) = 104975646124213634079915520844362156800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 1 = [7, 7, 7, 9, 7, 7, 9, 7, 9, 9, 0, 0, 3, 0, 3, 3, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 2) = -31904259569532029702811008871041529600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 2 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 3) = -31904259569532029702811008871041529600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 3 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 4) = -31904259569532029702811008871041529600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 4 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 5) = -31904259569532029702811008871041529600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 5 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 6) = -5230031521648895013710030160722457600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 6 = [6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked19 : score (Erd23Core.matrix 7 66635) = -98593613803549147589779065411990124800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root19_0, root19_1, root19_2, root19_3, root19_4, root19_5, root19_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
