import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root38_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 0) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 0 = [9, 9, 8, 8, 5, 6, 5, 4, 3, 3, 5, 4, 3, 6, 5, 3, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 1) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 1 = [9, 6, 5, 5, 8, 9, 8, 4, 3, 3, 4, 5, 3, 2, 1, 0, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 2) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 2 = [6, 9, 5, 5, 8, 4, 3, 9, 8, 3, 4, 2, 1, 5, 3, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 3) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 3 = [6, 5, 9, 5, 2, 4, 1, 5, 0, 3, 4, 8, 3, 9, 3, 8, 6, 1, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 4) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 4 = [6, 2, 4, 1, 5, 9, 5, 5, 0, 3, 4, 8, 3, 6, 1, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 5) = 1354937539895577183877646987548800 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 5 = [2, 6, 4, 1, 4, 6, 1, 8, 3, 3, 5, 5, 0, 9, 5, 3, 9, 3, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 6) = 3790040001715288350004832340422400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 6 = [2, 2, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked38 : score (Erd23Core.matrix 7 24851) = 11919665241088751453270714265715200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root38_0, root38_1, root38_2, root38_3, root38_4, root38_5, root38_6]
  decide +kernel

private theorem root39_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 0) = -1910386393468625807323359700406400 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 0 = [9, 9, 8, 11, 5, 6, 9, 4, 8, 8, 5, 4, 8, 6, 9, 8, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 1) = 58727821428398246760365214038400 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 1 = [9, 6, 5, 7, 8, 9, 9, 4, 5, 5, 4, 5, 3, 2, 1, 0, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 2) = 58727821428398246760365214038400 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 2 = [6, 9, 5, 7, 8, 4, 5, 9, 9, 5, 4, 2, 1, 5, 3, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 3) = 6013469005341559009152162022195200 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 3 = [6, 5, 9, 6, 2, 4, 2, 5, 1, 4, 4, 8, 3, 9, 3, 8, 6, 1, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 4) = 6013469005341559009152162022195200 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 4 = [6, 2, 4, 2, 5, 9, 6, 5, 1, 4, 4, 8, 3, 6, 1, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 5) = -1167170797226242906419228103612800 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 5 = [2, 6, 4, 2, 4, 6, 2, 8, 4, 4, 5, 5, 0, 9, 5, 3, 9, 3, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 6) = 227604373469465809996838494281600 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 6 = [7, 6, 5, 5, 5, 6, 5, 3, 4, 4, 1, 1, 0, 1, 2, 1, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked39 : score (Erd23Core.matrix 7 57619) = 9294440836314511608079305162729600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root39_0, root39_1, root39_2, root39_3, root39_4, root39_5, root39_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
