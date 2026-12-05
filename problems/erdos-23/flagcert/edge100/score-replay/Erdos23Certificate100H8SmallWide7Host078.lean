import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root78_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 0) = 8386553907464239191455325439667798400 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 0 = [10, 11, 9, 11, 9, 7, 9, 10, 11, 9, 9, 5, 9, 9, 11, 8, 5, 8, 3, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 1) = -3159654291090598772867423925260563200 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 1 = [10, 7, 9, 7, 9, 11, 9, 10, 7, 9, 5, 9, 5, 5, 0, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 2) = 19569993945582405831531997727102054400 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 2 = [10, 7, 6, 7, 9, 8, 9, 6, 7, 5, 5, 6, 5, 2, 0, 1, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 3) = 14974584439596569800753058095557225600 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 3 = [10, 6, 7, 6, 6, 5, 6, 2, 2, 1, 8, 9, 8, 6, 3, 5, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 4) = 19569993945582405831531997727102054400 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 4 = [7, 6, 10, 7, 6, 9, 7, 8, 5, 9, 2, 5, 0, 6, 1, 5, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 5) = 14974584439596569800753058095557225600 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 5 = [6, 7, 10, 6, 2, 6, 2, 5, 1, 6, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 6) = -28337548945779690646048664863263091200 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 6 = [7, 6, 7, 6, 6, 7, 5, 5, 3, 6, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked78 : score (Erd23Core.matrix 7 51315) = 45978507440951901037109348296462704000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root78_0, root78_1, root78_2, root78_3, root78_4, root78_5, root78_6]
  decide +kernel

private theorem root79_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 0) = -24568888770475435326089875026250857600 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 0 = [10, 11, 9, 9, 9, 7, 5, 10, 8, 5, 9, 5, 7, 9, 9, 5, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 1) = -18221086878687565614267487926321772800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 1 = [10, 7, 9, 6, 9, 11, 8, 10, 5, 8, 5, 9, 6, 5, 1, 4, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 2) = 3931063396810470946705570298891683200 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 2 = [10, 7, 6, 9, 9, 8, 11, 6, 9, 8, 5, 6, 9, 2, 3, 4, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 3) = -22621977879390597231965094277987440000 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 3 = [10, 6, 7, 5, 6, 5, 7, 2, 1, 0, 8, 9, 9, 6, 3, 5, 4, 5, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 4) = -11496245239515049790641762184913225600 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 4 = [7, 6, 10, 5, 6, 9, 6, 8, 3, 8, 2, 5, 1, 6, 1, 5, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 5) = 2338651939347061949003558246036524800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 5 = [6, 7, 10, 5, 2, 6, 2, 5, 0, 5, 6, 8, 4, 9, 5, 8, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 6) = -15271763234084896063747053747597897600 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 6 = [6, 2, 2, 2, 7, 6, 5, 1, 0, 2, 6, 3, 4, 1, 2, 2, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked79 : score (Erd23Core.matrix 7 149619) = -85910246665996011131002144618142985600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root79_0, root79_1, root79_2, root79_3, root79_4, root79_5, root79_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
