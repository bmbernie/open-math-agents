import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root22_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 0) = 75657685451358813166776662470494489600 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 0 = [11, 11, 9, 9, 11, 9, 8, 9, 8, 5, 11, 8, 9, 8, 9, 5, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 1) = 15630957231213106784028981570394377600 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 1 = [7, 7, 9, 6, 7, 9, 5, 9, 5, 8, 0, 3, 1, 3, 1, 4, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 2) = 15630957231213106784028981570394377600 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 2 = [7, 7, 6, 9, 7, 5, 9, 5, 9, 8, 0, 1, 3, 1, 3, 4, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 3) = -18969521815346116825298588068000771200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 3 = [7, 7, 6, 5, 7, 5, 6, 5, 5, 3, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 4) = -18969521815346116825298588068000771200 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 4 = [7, 7, 6, 5, 7, 5, 6, 5, 5, 3, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 5) = -60558054049267120618207148767800153600 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 5 = [6, 6, 6, 5, 2, 2, 2, 2, 1, 1, 3, 3, 4, 3, 3, 3, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root22_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133195) 6) = -60558054049267120618207148767800153600 := by
  have bank : codeBank (Erd23Core.matrix 7 133195) 6 = [6, 2, 2, 2, 6, 6, 5, 2, 1, 1, 3, 3, 4, 0, 1, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked22 : score (Erd23Core.matrix 7 133195) = -52135551815441448152176848060318604800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root22_0, root22_1, root22_2, root22_3, root22_4, root22_5, root22_6]
  decide +kernel

private theorem root23_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 0) = 47522794790152155234501840946989542400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 0 = [11, 11, 9, 8, 11, 9, 8, 9, 8, 6, 11, 8, 8, 8, 8, 4, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 1) = 2467938888214489206171343789644297600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 1 = [7, 7, 9, 5, 7, 9, 5, 9, 5, 9, 0, 3, 0, 3, 0, 5, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 2) = 3668808639123602661628585935444384000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 2 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 3) = 3668808639123602661628585935444384000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 3 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 4) = 3668808639123602661628585935444384000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 4 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 4, 0, 1, 0, 1, 0, 2, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 5) = 26457510475281559270571416273941648000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 5 = [6, 6, 6, 9, 2, 2, 4, 2, 4, 4, 3, 3, 8, 3, 8, 8, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root23_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050699) 6) = -4736975785016022382810048774968960000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050699) 6 = [2, 2, 2, 6, 2, 2, 4, 2, 4, 4, 0, 0, 5, 0, 5, 5, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked23 : score (Erd23Core.matrix 7 1050699) = 82717694286002989313320310041939680000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root23_0, root23_1, root23_2, root23_3, root23_4, root23_5, root23_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
