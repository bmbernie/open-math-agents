import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root42_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 0) = 308110403359871678090013094701849600 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 0 = [9, 9, 8, 8, 6, 5, 5, 3, 3, 3, 6, 3, 3, 5, 5, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 1) = 308110403359871678090013094701849600 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 1 = [9, 6, 5, 5, 9, 8, 8, 3, 3, 3, 6, 3, 3, 1, 1, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 2) = 308110403359871678090013094701849600 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 2 = [6, 9, 5, 5, 9, 3, 3, 8, 8, 3, 6, 1, 1, 3, 3, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 3) = 308110403359871678090013094701849600 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 3 = [6, 9, 5, 5, 6, 1, 1, 3, 3, 0, 9, 3, 3, 8, 8, 3, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 4) = 308110403359871678090013094701849600 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 4 = [6, 6, 1, 1, 9, 5, 5, 3, 3, 0, 9, 3, 3, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 5) = -37765256766363559781583047111376000 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 5 = [2, 2, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root42_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 787) 6) = -37765256766363559781583047111376000 := by
  have bank : codeBank (Erd23Core.matrix 7 787) 6 = [2, 2, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1, 0, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked42 : score (Erd23Core.matrix 7 787) = 1465021503266631270886899379286496000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root42_0, root42_1, root42_2, root42_3, root42_4, root42_5, root42_6]
  decide +kernel

private theorem root43_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 0) = 61652713768767561095673349262515200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 0 = [9, 9, 8, 8, 6, 5, 5, 3, 3, 4, 6, 3, 3, 5, 5, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 1) = 61652713768767561095673349262515200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 1 = [9, 6, 5, 5, 9, 8, 8, 3, 3, 4, 6, 3, 3, 1, 1, 1, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 2) = 61652713768767561095673349262515200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 2 = [6, 9, 5, 5, 9, 3, 3, 8, 8, 4, 6, 1, 1, 3, 3, 1, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 3) = 61652713768767561095673349262515200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 3 = [6, 9, 5, 5, 6, 1, 1, 3, 3, 1, 9, 3, 3, 8, 8, 4, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 4) = 61652713768767561095673349262515200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 4 = [6, 6, 1, 1, 9, 5, 5, 3, 3, 1, 9, 3, 3, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 5) = -62530225279857075582788192492400000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 5 = [2, 2, 1, 4, 1, 2, 4, 1, 3, 3, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root43_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049363) 6) = -62530225279857075582788192492400000 := by
  have bank : codeBank (Erd23Core.matrix 7 1049363) 6 = [2, 2, 1, 4, 1, 2, 4, 1, 3, 3, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked43 : score (Erd23Core.matrix 7 1049363) = 183203118284123654312790361327776000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root43_0, root43_1, root43_2, root43_3, root43_4, root43_5, root43_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
