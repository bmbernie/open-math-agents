import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root38_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 0) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 0 = [9, 9, 8, 8, 5, 6, 5, 4, 3, 3, 5, 4, 3, 6, 5, 3, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 1) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 1 = [9, 6, 5, 5, 8, 9, 8, 4, 3, 3, 4, 5, 3, 2, 1, 0, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 2) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 2 = [6, 9, 5, 5, 8, 4, 3, 9, 8, 3, 4, 2, 1, 5, 3, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 3) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 3 = [6, 5, 9, 5, 2, 4, 1, 5, 0, 3, 4, 8, 3, 9, 3, 8, 6, 1, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 4) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 4 = [6, 2, 4, 1, 5, 9, 5, 5, 0, 3, 4, 8, 3, 6, 1, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 5) = -27058275521004041595741172306186454400 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 5 = [2, 6, 4, 1, 4, 6, 1, 8, 3, 3, 5, 5, 0, 9, 5, 3, 9, 3, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root38_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 24851) 6) = 154524739209015536219405237666634489600 := by
  have bank : codeBank (Erd23Core.matrix 7 24851) 6 = [2, 2, 1, 1, 1, 2, 1, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked38 : score (Erd23Core.matrix 7 24851) = -7824913917008713355041796170484236800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root38_0, root38_1, root38_2, root38_3, root38_4, root38_5, root38_6]
  decide +kernel

private theorem root39_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 0) = -34286481560818922593897867346401075200 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 0 = [9, 9, 8, 11, 5, 6, 9, 4, 8, 8, 5, 4, 8, 6, 9, 8, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 1) = -12356103829317697239720994198530950400 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 1 = [9, 6, 5, 7, 8, 9, 9, 4, 5, 5, 4, 5, 3, 2, 1, 0, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 2) = -12356103829317697239720994198530950400 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 2 = [6, 9, 5, 7, 8, 4, 5, 9, 9, 5, 4, 2, 1, 5, 3, 0, 6, 3, 1, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 3) = 19569040741666256289965572855997721600 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 3 = [6, 5, 9, 6, 2, 4, 2, 5, 1, 4, 4, 8, 3, 9, 3, 8, 6, 1, 3, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 4) = 19569040741666256289965572855997721600 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 4 = [6, 2, 4, 2, 5, 9, 6, 5, 1, 4, 4, 8, 3, 6, 1, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 5) = 8150512289566938935398384307346345600 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 5 = [2, 6, 4, 2, 4, 6, 2, 8, 4, 4, 5, 5, 0, 9, 5, 3, 9, 3, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root39_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 57619) 6) = 26267194397517198376851241141770547200 := by
  have bank : codeBank (Erd23Core.matrix 7 57619) 6 = [7, 6, 5, 5, 5, 6, 5, 3, 4, 4, 1, 1, 0, 1, 2, 1, 1, 1, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked39 : score (Erd23Core.matrix 7 57619) = 14557098950962332818840915417649360000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root39_0, root39_1, root39_2, root39_3, root39_4, root39_5, root39_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
