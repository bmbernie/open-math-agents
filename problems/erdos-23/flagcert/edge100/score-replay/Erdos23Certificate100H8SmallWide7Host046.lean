import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root46_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 0) = 10985792131186420655742514617799353600 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 0 = [9, 9, 11, 9, 6, 9, 7, 8, 5, 9, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 1) = 10985792131186420655742514617799353600 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 1 = [9, 6, 7, 9, 9, 9, 11, 5, 8, 9, 6, 3, 8, 1, 4, 3, 5, 9, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 2) = 6944668372962069140114135318699654400 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 2 = [6, 9, 7, 6, 9, 5, 3, 9, 8, 5, 6, 1, 2, 3, 4, 1, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 3) = 6944668372962069140114135318699654400 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 3 = [6, 9, 6, 7, 6, 2, 1, 4, 3, 1, 9, 3, 5, 8, 9, 5, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 4) = 58169696892547646246958436551964300800 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 4 = [6, 6, 2, 2, 9, 6, 5, 4, 3, 1, 9, 3, 4, 5, 6, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 5) = -38931008062867277059987516657061683200 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 5 = [7, 6, 5, 6, 5, 6, 5, 4, 3, 3, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root46_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67347) 6) = -38931008062867277059987516657061683200 := by
  have bank : codeBank (Erd23Core.matrix 7 67347) 6 = [6, 7, 5, 6, 1, 2, 2, 1, 1, 1, 5, 4, 3, 6, 5, 3, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked46 : score (Erd23Core.matrix 7 67347) = 16168601775110071718696703110838950400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root46_0, root46_1, root46_2, root46_3, root46_4, root46_5, root46_6]
  decide +kernel

private theorem root47_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 0) = -13909076636517179782171546127599526400 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 0 = [9, 9, 11, 8, 6, 9, 6, 8, 3, 8, 6, 8, 4, 9, 5, 8, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 1) = 33407701926191759550040541930489875200 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 1 = [9, 6, 7, 5, 9, 9, 9, 5, 3, 5, 6, 3, 5, 1, 1, 0, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 2) = -5420033240731585778646777307435545600 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 2 = [6, 9, 7, 5, 9, 5, 4, 9, 8, 5, 6, 1, 2, 3, 3, 0, 5, 6, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 3) = -13909076636517179782171546127599526400 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 3 = [6, 9, 6, 9, 6, 2, 4, 4, 8, 4, 9, 3, 8, 8, 11, 8, 5, 9, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 4) = -5420033240731585778646777307435545600 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 4 = [6, 6, 2, 1, 9, 6, 5, 4, 5, 1, 9, 3, 3, 5, 7, 0, 8, 9, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 5) = -14480858975023835315257681132702992000 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 5 = [7, 6, 5, 5, 5, 6, 5, 4, 4, 3, 1, 1, 0, 2, 2, 0, 2, 1, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root47_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263955) 6) = -14480858975023835315257681132702992000 := by
  have bank : codeBank (Erd23Core.matrix 7 263955) 6 = [2, 6, 1, 2, 4, 2, 2, 5, 4, 1, 5, 1, 0, 7, 5, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked47 : score (Erd23Core.matrix 7 263955) = -34212235778353442202111467204986252800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root47_0, root47_1, root47_2, root47_3, root47_4, root47_5, root47_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
