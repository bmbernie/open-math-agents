import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root32_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 0) = -31688304695111547420466639977776448000 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 0 = [11, 9, 8, 8, 9, 8, 8, 6, 5, 4, 8, 8, 8, 4, 3, 4, 4, 3, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 1) = -4014815153011318223927369377538371200 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 1 = [7, 9, 5, 5, 9, 5, 5, 9, 8, 4, 3, 0, 0, 5, 3, 1, 5, 3, 1, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 2) = 17140107521160600884994357539743305600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 2 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 4, 1, 0, 0, 2, 1, 1, 1, 0, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 3) = 17140107521160600884994357539743305600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 3 = [7, 6, 5, 5, 5, 5, 5, 4, 3, 4, 1, 0, 0, 2, 1, 1, 1, 0, 1, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 4) = -13345439154785879168459598769955721600 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 4 = [6, 6, 9, 5, 2, 4, 1, 4, 1, 5, 3, 8, 3, 8, 3, 9, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 5) = 22073596229112644693593508690268432000 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 5 = [2, 2, 6, 4, 2, 4, 4, 4, 4, 8, 0, 5, 3, 5, 3, 9, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root32_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1065099) 6) = -41770012970320411631611571722761638400 := by
  have bank : codeBank (Erd23Core.matrix 7 1065099) 6 = [2, 2, 2, 4, 2, 1, 4, 1, 4, 5, 0, 1, 3, 1, 3, 6, 0, 3, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked32 : score (Erd23Core.matrix 7 1065099) = -34464760701795309980882956078277136000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root32_0, root32_1, root32_2, root32_3, root32_4, root32_5, root32_6]
  decide +kernel

private theorem root33_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 0) = 59209310568901190233227023397267417600 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 0 = [9, 8, 8, 8, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 1) = 59209310568901190233227023397267417600 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 1 = [9, 5, 5, 5, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 2) = -64197181113231439792869405927587654400 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 2 = [6, 5, 5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 3) = -64197181113231439792869405927587654400 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 3 = [6, 5, 5, 5, 1, 1, 1, 0, 0, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 4) = 53806639243026429871140174346156032000 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 4 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 5) = 53806639243026429871140174346156032000 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 5 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root33_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 19) 6) = 53806639243026429871140174346156032000 := by
  have bank : codeBank (Erd23Core.matrix 7 19) 6 = [2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked33 : score (Erd23Core.matrix 7 19) = 151444176640418790494135757977827622400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root33_0, root33_1, root33_2, root33_3, root33_4, root33_5, root33_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
