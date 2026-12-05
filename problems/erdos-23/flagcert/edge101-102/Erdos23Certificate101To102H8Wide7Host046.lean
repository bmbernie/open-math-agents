import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root46_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 0) = -1722262329854026277453099893036800 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 0 = [9, 9, 11, 9, 6, 9, 7, 8, 5, 9, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 1) = -1722262329854026277453099893036800 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 1 = [9, 6, 7, 9, 9, 9, 11, 5, 8, 9, 6, 3, 8, 1, 4, 3, 5, 9, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 2) = -3844671087365616084313106087625600 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 2 = [6, 9, 7, 6, 9, 5, 3, 9, 8, 5, 6, 1, 2, 3, 4, 1, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 3) = -3844671087365616084313106087625600 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 3 = [6, 9, 6, 7, 6, 2, 1, 4, 3, 1, 9, 3, 5, 8, 9, 5, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 4) = 5458583396188225244996446214592000 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 4 = [6, 6, 2, 2, 9, 6, 5, 4, 3, 1, 9, 3, 4, 5, 6, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 5) = 1336013416949765717375619131894400 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 5 = [7, 6, 5, 6, 5, 6, 5, 4, 3, 3, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 6) = 1336013416949765717375619131894400 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 6 = [6, 7, 5, 6, 1, 2, 2, 1, 1, 1, 5, 4, 3, 6, 5, 3, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked46 : score (Erd23Core.matrix 7 67347) = -3003256604351528043784727482944000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root46_0, root46_1, root46_2, root46_3, root46_4, root46_5, root46_6]
  decide +kernel

private theorem root47_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 0) = -2413562843730577006090336006339200 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 0 = [9, 9, 11, 8, 6, 9, 6, 8, 3, 8, 6, 8, 4, 9, 5, 8, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 1) = 4367074459562866064366999127820800 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 1 = [9, 6, 7, 5, 9, 9, 9, 5, 3, 5, 6, 3, 5, 1, 1, 0, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 2) = 165664607838426800499052714780800 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 2 = [6, 9, 7, 5, 9, 5, 4, 9, 8, 5, 6, 1, 2, 3, 3, 0, 5, 6, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 3) = -2413562843730577006090336006339200 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 3 = [6, 9, 6, 9, 6, 2, 4, 4, 8, 4, 9, 3, 8, 8, 11, 8, 5, 9, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 4) = 165664607838426800499052714780800 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 4 = [6, 6, 2, 1, 9, 6, 5, 4, 5, 1, 9, 3, 3, 5, 7, 0, 8, 9, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 5) = 452715842921507155084904010432000 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 5 = [7, 6, 5, 5, 5, 6, 5, 4, 4, 3, 1, 1, 0, 2, 2, 0, 2, 1, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 6) = 452715842921507155084904010432000 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 6 = [2, 6, 1, 2, 4, 2, 2, 5, 4, 1, 5, 1, 0, 7, 5, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked47 : score (Erd23Core.matrix 7 263955) = 776709673621579963354240565568000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root47_0, root47_1, root47_2, root47_3, root47_4, root47_5, root47_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
