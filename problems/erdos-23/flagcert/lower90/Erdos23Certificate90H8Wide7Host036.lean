import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root36_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 0) = 222155203616285245756055039445580800 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 0 = [9, 9, 8, 8, 5, 6, 5, 3, 4, 3, 5, 4, 3, 5, 6, 3, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 1) = -42142101327256225280165896332355200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 1 = [9, 6, 5, 5, 8, 9, 8, 3, 4, 3, 4, 5, 3, 1, 2, 0, 5, 4, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 2) = -42142101327256225280165896332355200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 2 = [6, 9, 5, 5, 8, 4, 3, 8, 9, 3, 4, 2, 1, 3, 5, 0, 4, 5, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 3) = 182639496868912869330562759278028800 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 3 = [6, 5, 9, 5, 2, 4, 1, 3, 1, 3, 4, 8, 3, 8, 4, 8, 4, 2, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 4) = 182639496868912869330562759278028800 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 4 = [6, 2, 1, 4, 5, 5, 9, 1, 3, 3, 4, 3, 8, 2, 4, 3, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 5) = -115241986297273466254732316467459200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 5 = [2, 6, 1, 1, 4, 2, 1, 3, 3, 1, 5, 1, 0, 5, 5, 1, 4, 3, 2, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root36_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 532755) 6) = -115241986297273466254732316467459200 := by
  have bank : codeBank (Erd23Core.matrix 7 532755) 6 = [2, 2, 4, 1, 1, 6, 1, 3, 1, 3, 1, 5, 0, 4, 2, 3, 5, 1, 5, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked36 : score (Erd23Core.matrix 7 532755) = 272666022105051601347384132402009600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root36_0, root36_1, root36_2, root36_3, root36_4, root36_5, root36_6]
  decide +kernel

private theorem root37_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 0) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 0 = [9, 9, 8, 8, 5, 6, 5, 3, 4, 4, 5, 4, 3, 5, 6, 4, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 1) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 1 = [9, 6, 5, 5, 8, 9, 8, 3, 4, 4, 4, 5, 3, 1, 2, 1, 5, 4, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 2) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 2 = [6, 9, 5, 5, 8, 4, 3, 8, 9, 4, 4, 2, 1, 3, 5, 1, 4, 5, 2, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 3) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 3 = [6, 5, 9, 5, 2, 4, 1, 3, 1, 5, 4, 8, 3, 8, 4, 9, 4, 2, 5, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 4) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 4 = [6, 2, 1, 4, 5, 5, 9, 1, 3, 5, 4, 3, 8, 2, 4, 5, 4, 8, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 5) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 5 = [2, 6, 1, 4, 4, 2, 4, 3, 8, 5, 5, 1, 3, 5, 9, 5, 4, 8, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root37_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1581331) 6) = 259726725229178623431120623179200000 := by
  have bank : codeBank (Erd23Core.matrix 7 1581331) 6 = [2, 2, 4, 4, 1, 6, 4, 3, 5, 8, 1, 5, 3, 4, 6, 8, 5, 5, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked37 : score (Erd23Core.matrix 7 1581331) = 1818087076604250364017844362254400000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root37_0, root37_1, root37_2, root37_3, root37_4, root37_5, root37_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
