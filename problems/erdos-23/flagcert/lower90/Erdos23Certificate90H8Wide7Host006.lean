import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root6_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 0) = -73044496779036740873170248854044800 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 0 = [4, 8, 8, 3, 8, 8, 3, 11, 8, 8, 4, 4, 1, 8, 3, 3, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 1) = -19850347170948124952211189933187200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 1 = [4, 5, 5, 3, 5, 5, 3, 7, 5, 5, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 2) = 155478496803077422866856163914915200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 2 = [4, 2, 2, 1, 4, 4, 3, 2, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 3) = 155478496803077422866856163914915200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 3 = [4, 2, 2, 1, 4, 4, 3, 2, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 4) = -19850347170948124952211189933187200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 4 = [5, 5, 7, 5, 4, 5, 3, 5, 3, 5, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 5) = -19850347170948124952211189933187200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 5 = [5, 5, 7, 5, 4, 5, 3, 5, 3, 5, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root6_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1121) 6) = -89452338735339687695457637167523200 := by
  have bank : codeBank (Erd23Core.matrix 7 1121) 6 = [1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked6 : score (Erd23Core.matrix 7 1121) = 88909116578934042308450872008700800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root6_0, root6_1, root6_2, root6_3, root6_4, root6_5, root6_6]
  decide +kernel

private theorem root7_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 0) = 860915884780877859796508917250918400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 0 = [4, 8, 8, 8, 8, 8, 8, 11, 11, 11, 4, 4, 4, 8, 8, 8, 8, 8, 8, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 1) = 36577629601455793028230228661654400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 1 = [4, 5, 5, 5, 5, 5, 5, 7, 7, 7, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 2) = 248327158391501373404404128105638400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 2 = [4, 2, 2, 2, 4, 4, 4, 2, 2, 2, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 3) = 248327158391501373404404128105638400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 3 = [4, 2, 2, 2, 4, 4, 4, 2, 2, 2, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 4) = 36577629601455793028230228661654400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 4 = [5, 5, 7, 7, 4, 5, 5, 5, 5, 7, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 5) = 36577629601455793028230228661654400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 5 = [5, 5, 7, 7, 4, 5, 5, 5, 5, 7, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root7_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33889) 6) = 36577629601455793028230228661654400 := by
  have bank : codeBank (Erd23Core.matrix 7 33889) 6 = [5, 5, 7, 7, 4, 5, 5, 5, 5, 7, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked7 : score (Erd23Core.matrix 7 33889) = 1503880719969703778718238088108812800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root7_0, root7_1, root7_2, root7_3, root7_4, root7_5, root7_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
