import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root30_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 0) = -30643638589592634249828610197060643200 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 0 = [11, 9, 8, 8, 9, 8, 8, 6, 5, 3, 8, 8, 8, 4, 3, 3, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 1) = 43165573298734937211017620448462870400 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 1 = [7, 9, 5, 5, 9, 5, 5, 9, 8, 3, 3, 0, 0, 5, 3, 0, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 2) = -4001695765166907078028683615788313600 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 2 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 3, 1, 0, 0, 2, 1, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 3) = -4001695765166907078028683615788313600 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 3 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 3, 1, 0, 0, 2, 1, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 4) = 35040773949771025824521027007030825600 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 4 = [6, 6, 9, 5, 2, 4, 1, 4, 1, 3, 3, 8, 3, 8, 3, 8, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 5) = -6049139665154908877946457770501705600 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 5 = [2, 2, 6, 1, 2, 4, 1, 4, 1, 3, 0, 5, 0, 5, 0, 5, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root30_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16523) 6) = 56443407427847683606900909710764764800 := by
  have bank : codeBank (Erd23Core.matrix 7 16523) 6 = [2, 2, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked30 : score (Erd23Core.matrix 7 16523) = 89953584891272289358607121967119484800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root30_0, root30_1, root30_2, root30_3, root30_4, root30_5, root30_6]
  decide +kernel

private theorem root31_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 0) = -65385894746901765502403490579781708800 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 0 = [11, 9, 8, 8, 9, 8, 8, 6, 6, 3, 8, 8, 8, 4, 4, 3, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 1) = 96379545545724597022784201055847891200 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 1 = [7, 9, 5, 5, 9, 5, 5, 9, 9, 3, 3, 0, 0, 5, 5, 0, 5, 5, 0, 7] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 2) = 8289518901121231171871349382007040000 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 2 = [7, 6, 5, 5, 5, 5, 5, 4, 4, 3, 1, 0, 0, 2, 2, 0, 1, 1, 0, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 3) = 8289518901121231171871349382007040000 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 3 = [7, 6, 5, 5, 5, 5, 5, 4, 4, 3, 1, 0, 0, 2, 2, 0, 1, 1, 0, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 4) = -65385894746901765502403490579781708800 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 4 = [6, 6, 9, 9, 2, 4, 4, 4, 4, 8, 3, 8, 8, 8, 8, 11, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 5) = 8289518901121231171871349382007040000 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 5 = [2, 2, 6, 1, 2, 4, 1, 4, 1, 5, 0, 5, 0, 5, 0, 7, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root31_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540811) 6) = 8289518901121231171871349382007040000 := by
  have bank : codeBank (Erd23Core.matrix 7 540811) 6 = [2, 2, 6, 1, 2, 4, 1, 4, 1, 5, 0, 5, 0, 5, 0, 7, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked31 : score (Erd23Core.matrix 7 540811) = -1234168343594009294537382575687366400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root31_0, root31_1, root31_2, root31_3, root31_4, root31_5, root31_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
