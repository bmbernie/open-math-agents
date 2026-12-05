import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root22_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 0) = 8109014132339950522446992420582400 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 0 = [11, 11, 9, 9, 11, 9, 8, 9, 8, 5, 11, 8, 9, 8, 9, 5, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 1) = 2768765547970665216744566911315200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 1 = [7, 7, 9, 6, 7, 9, 5, 9, 5, 8, 0, 3, 1, 3, 1, 4, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 2) = 2768765547970665216744566911315200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 2 = [7, 7, 6, 9, 7, 5, 9, 5, 9, 8, 0, 1, 3, 1, 3, 4, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 3) = -1329200427307812073587181161907200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 3 = [7, 7, 6, 5, 7, 5, 6, 5, 5, 3, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 4) = -1329200427307812073587181161907200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 4 = [7, 7, 6, 5, 7, 5, 6, 5, 5, 3, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 5) = -3597693674450440293859785275174400 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 5 = [6, 6, 6, 5, 2, 2, 2, 2, 1, 1, 3, 3, 4, 3, 3, 3, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 6) = -3597693674450440293859785275174400 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 6 = [6, 2, 2, 2, 6, 6, 5, 2, 1, 1, 3, 3, 4, 0, 1, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked22 : score (Erd23Core.matrix 7 133195) = 3792757024764776221042193369049600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root22_0, root22_1, root22_2, root22_3, root22_4, root22_5, root22_6]
  decide +kernel

private theorem root23_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 0) = 7007173964725531031773314942873600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 0 = [11, 11, 9, 8, 11, 9, 8, 9, 8, 6, 11, 8, 8, 8, 8, 4, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 1) = -1186506492435813416408173015891200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 1 = [7, 7, 9, 5, 7, 9, 5, 9, 5, 9, 0, 3, 0, 3, 0, 5, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 2) = -426760772332767248567432694499200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 2 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 3) = -426760772332767248567432694499200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 3 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 4) = -426760772332767248567432694499200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 4 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 5) = 858851927382541230455917015785600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 5 = [6, 6, 6, 9, 2, 2, 4, 2, 4, 4, 3, 3, 8, 3, 8, 8, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 6) = -547252375094091048742139918476800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 6 = [2, 2, 2, 6, 2, 2, 4, 2, 4, 4, 0, 0, 5, 0, 5, 5, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked23 : score (Erd23Core.matrix 7 1050699) = 4851984707579866051376620940793600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root23_0, root23_1, root23_2, root23_3, root23_4, root23_5, root23_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
