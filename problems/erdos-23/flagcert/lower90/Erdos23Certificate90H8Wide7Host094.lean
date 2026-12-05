import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root94_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 0) = 621440544458010672729960680584252800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 0 = [10, 10, 10, 11, 7, 7, 9, 7, 9, 9, 7, 7, 9, 7, 9, 9, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 1) = -56209868997162880435427859496675200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 1 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 2) = -56209868997162880435427859496675200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 2 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 3) = -154617906993236872648267953828556800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 3 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 4) = -154617906993236872648267953828556800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 4 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 5) = -154617906993236872648267953828556800 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 5 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 6) = 73180112698685182400800085337811200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 6 = [7, 6, 6, 6, 6, 6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked94 : score (Erd23Core.matrix 7 39347) = 118347198182659476315101185443043200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root94_0, root94_1, root94_2, root94_3, root94_4, root94_5, root94_6]
  decide +kernel

private theorem root95_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 0) = 6394544623529766492323435174736000 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 0 = [10, 10, 10, 9, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 1) = -27417113402662899216127645573708800 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 1 = [10, 10, 10, 9, 11, 11, 11, 11, 11, 11, 10, 10, 9, 10, 9, 9, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 2) = 1136562378835258269586360138359859200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 2 = [10, 10, 10, 6, 11, 11, 8, 11, 8, 8, 10, 10, 6, 10, 6, 6, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 3) = 6394544623529766492323435174736000 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 3 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 4) = 6394544623529766492323435174736000 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 4 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 5) = 6394544623529766492323435174736000 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 5 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 6) = -121495408100765164817621409084422400 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 6 = [6, 7, 7, 7, 2, 2, 2, 0, 0, 0, 6, 6, 6, 7, 7, 7, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked95 : score (Erd23Core.matrix 7 72115) = 1013228035825949271521904824400672000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root95_0, root95_1, root95_2, root95_3, root95_4, root95_5, root95_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
