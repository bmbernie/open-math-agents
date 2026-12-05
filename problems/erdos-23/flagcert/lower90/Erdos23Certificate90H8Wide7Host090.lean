import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root90_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 0) = 36395780735606034363981459788304000 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 0 = [10, 10, 9, 9, 7, 7, 7, 7, 7, 7, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 1) = -48527413406182522584271406206252800 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 1 = [10, 10, 9, 9, 11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 2) = 661097331330763490500915413615225600 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 2 = [10, 10, 6, 6, 11, 8, 8, 8, 8, 3, 10, 6, 6, 6, 6, 2, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 3) = 36395780735606034363981459788304000 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 3 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 4) = 36395780735606034363981459788304000 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 4 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 5) = -133319149556469373516093755071529600 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 5 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 6) = -133319149556469373516093755071529600 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 6 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked90 : score (Erd23Core.matrix 7 68019) = 455118961018460323976400876630825600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root90_0, root90_1, root90_2, root90_3, root90_4, root90_5, root90_6]
  decide +kernel

private theorem root91_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 0) = 130747946504881237897493614076236800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 0 = [10, 10, 9, 9, 7, 7, 5, 7, 5, 5, 7, 5, 7, 5, 7, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 1) = 31802845406537537939289912178118400 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 1 = [10, 10, 9, 6, 11, 11, 8, 11, 8, 8, 10, 9, 6, 9, 6, 4, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 2) = 31802845406537537939289912178118400 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 2 = [10, 10, 6, 9, 11, 8, 11, 8, 11, 8, 10, 6, 9, 6, 9, 4, 8, 11, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 3) = 130747946504881237897493614076236800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 3 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 4) = 130747946504881237897493614076236800 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 4 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 5) = 5385418253572212567950001384297600 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 5 = [6, 7, 7, 5, 2, 2, 2, 0, 0, 0, 6, 6, 4, 7, 5, 5, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 6) = 5385418253572212567950001384297600 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 6 = [6, 2, 2, 2, 7, 7, 5, 0, 0, 0, 6, 6, 4, 2, 2, 2, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked91 : score (Erd23Core.matrix 7 133555) = 466620366834863214706960669353542400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root91_0, root91_1, root91_2, root91_3, root91_4, root91_5, root91_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
