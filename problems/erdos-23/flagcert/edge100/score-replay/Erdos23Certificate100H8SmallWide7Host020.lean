import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root20_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 0) = 34224275189225271594833698821515942400 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 0 = [11, 11, 9, 8, 11, 9, 8, 9, 8, 5, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 1) = 35165766326286924738621472492537891200 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 1 = [7, 7, 9, 5, 7, 9, 5, 9, 5, 8, 0, 3, 0, 3, 0, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 2) = 2468785313159420414998262186043388800 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 2 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 3) = 2468785313159420414998262186043388800 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 3 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 4) = 2468785313159420414998262186043388800 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 4 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 5) = -52597337029767351855783857124311817600 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 5 = [6, 6, 6, 5, 2, 2, 1, 2, 1, 1, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 6) = 9310800513234579092992614836876457600 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 6 = [2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked20 : score (Erd23Core.matrix 7 2123) = 33509860938457684815658715584748640000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root20_0, root20_1, root20_2, root20_3, root20_4, root20_5, root20_6]
  decide +kernel

private theorem root21_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 0) = -100711518650406362660594278997871273600 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 0 = [11, 11, 9, 9, 11, 9, 9, 9, 9, 7, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 1) = -60526019139097281412503695246689939200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 1 = [7, 7, 9, 9, 7, 9, 9, 9, 9, 11, 0, 3, 3, 3, 3, 8, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 2) = 30830050851340183861354339367813587200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 2 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 3) = 30830050851340183861354339367813587200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 3 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 4) = 30830050851340183861354339367813587200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 4 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 5) = -40718952781007512373473190848255872000 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 5 = [6, 6, 6, 7, 2, 2, 1, 2, 1, 1, 3, 3, 5, 3, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 6) = -40718952781007512373473190848255872000 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 6 = [6, 6, 6, 7, 2, 2, 1, 2, 1, 1, 3, 3, 5, 3, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked21 : score (Erd23Core.matrix 7 67659) = -150185290797498117235981337837632195200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root21_0, root21_1, root21_2, root21_3, root21_4, root21_5, root21_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
