import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root86_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 0) = -1515855950145129041985684220934400 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 0 = [10, 10, 11, 9, 7, 9, 7, 9, 7, 9, 7, 9, 5, 9, 5, 8, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 1) = 3650323364284014220359871360569600 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 1 = [10, 10, 7, 9, 11, 9, 11, 9, 11, 9, 10, 5, 9, 5, 9, 3, 8, 11, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 2) = 2001173584614876915734882918419200 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 2 = [10, 10, 7, 6, 11, 9, 8, 9, 8, 5, 10, 5, 6, 5, 6, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 3) = -335672019634696720732212355468800 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 3 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 1, 10, 8, 9, 5, 7, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 4) = -335672019634696720732212355468800 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 4 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 1, 10, 8, 9, 5, 7, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 5) = -660446962197472699888722927782400 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 5 = [7, 6, 6, 6, 6, 6, 5, 3, 3, 3, 2, 2, 1, 2, 2, 2, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 6) = -368134310684271283968329454124800 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 6 = [6, 7, 7, 6, 2, 2, 2, 0, 1, 1, 6, 6, 3, 7, 5, 5, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked86 : score (Erd23Core.matrix 7 66995) = 2435715686602624668787592965209600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root86_0, root86_1, root86_2, root86_3, root86_4, root86_5, root86_6]
  decide +kernel

private theorem root87_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 0) = -1902817242595084118047439019494400 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 0 = [10, 10, 11, 8, 7, 9, 6, 9, 5, 8, 7, 9, 6, 9, 5, 8, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 1) = -982165526777754519773261212339200 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 1 = [10, 10, 7, 5, 11, 9, 9, 9, 8, 5, 10, 5, 7, 5, 5, 0, 8, 9, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 2) = -982165526777754519773261212339200 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 2 = [10, 10, 7, 5, 11, 9, 9, 9, 8, 5, 10, 5, 7, 5, 5, 0, 8, 9, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 3) = -1902817242595084118047439019494400 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 3 = [10, 7, 6, 9, 7, 6, 9, 1, 3, 4, 10, 8, 11, 5, 9, 8, 5, 9, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 4) = 8044793721602170426681985514240000 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 1, 1, 10, 8, 8, 5, 6, 3, 5, 6, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 5) = -2192547261595708488710157638227200 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 5 = [7, 6, 6, 5, 6, 6, 5, 3, 4, 3, 2, 2, 0, 2, 2, 1, 2, 2, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 6) = -2192547261595708488710157638227200 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 6 = [2, 6, 2, 2, 6, 2, 2, 3, 4, 1, 7, 2, 0, 6, 5, 1, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked87 : score (Erd23Core.matrix 7 263603) = -2110266340334923826379730225881600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root87_0, root87_1, root87_2, root87_3, root87_4, root87_5, root87_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
