import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root88_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 0) = 138021497706177228372022380975696000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 0 = [10, 10, 11, 8, 7, 9, 5, 9, 5, 9, 7, 9, 5, 9, 5, 9, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 1) = -363338040812095667060418417716620800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 1 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 2) = -363338040812095667060418417716620800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 2 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 3) = 171204016132556293597111033575465600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 3 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 4) = 171204016132556293597111033575465600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 5) = -138271573908931407413844975035990400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 5 = [7, 6, 6, 9, 6, 6, 9, 3, 8, 8, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 6) = -70533060862873379090737353904598400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 6 = [2, 2, 2, 6, 2, 2, 6, 0, 5, 5, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked88 : score (Erd23Core.matrix 7 1050035) = -455051186424706305059174716247203200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root88_0, root88_1, root88_2, root88_3, root88_4, root88_5, root88_6]
  decide +kernel

private theorem root89_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 0) = -165517352808457221686219678048044800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 0 = [10, 10, 9, 8, 7, 7, 5, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 1) = 93050656862810328192471902092166400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 1 = [10, 10, 9, 5, 11, 11, 8, 11, 8, 8, 10, 9, 5, 9, 5, 3, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 2) = 531130855424309129994978668700297600 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 2 = [10, 10, 6, 5, 11, 8, 8, 8, 8, 3, 10, 6, 5, 6, 5, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 3) = -165517352808457221686219678048044800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 3 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 4) = -165517352808457221686219678048044800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 4 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 5) = -134394508206770080751897428428307200 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 5 = [6, 7, 7, 5, 2, 2, 1, 0, 0, 0, 6, 6, 3, 7, 5, 5, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 6) = -15901441264119997925902585489420800 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 6 = [2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked89 : score (Erd23Core.matrix 7 2483) = -22666495609142285549008477269398400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root89_0, root89_1, root89_2, root89_3, root89_4, root89_5, root89_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
