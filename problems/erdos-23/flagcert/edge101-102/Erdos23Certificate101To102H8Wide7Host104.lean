import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root104_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 0) = -1508522071899516494229985745030400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 0 = [10, 10, 11, 11, 7, 10, 9, 10, 9, 11, 7, 10, 9, 10, 9, 11, 7, 3, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 1) = 661739565997489525234767304934400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 1 = [10, 10, 7, 7, 11, 10, 9, 10, 9, 7, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 2) = 661739565997489525234767304934400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 2 = [10, 10, 7, 7, 11, 10, 9, 10, 9, 7, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 3) = -3006962546547259720324043775820800 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 3 = [10, 7, 10, 6, 7, 10, 6, 7, 1, 6, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 4) = -3006962546547259720324043775820800 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 4 = [10, 7, 10, 6, 7, 10, 6, 7, 1, 6, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 5) = 661739565997489525234767304934400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 5 = [7, 10, 10, 7, 10, 10, 7, 11, 9, 9, 7, 7, 0, 10, 5, 5, 10, 5, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 6) = -1764378934196333745604491021398400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 6 = [7, 6, 6, 7, 6, 6, 7, 3, 6, 6, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked104 : score (Erd23Core.matrix 7 58803) = -7301607401197901104778262403267200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root104_0, root104_1, root104_2, root104_3, root104_4, root104_5, root104_6]
  decide +kernel

private theorem root105_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 0) = 511873271472479354091122422060800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 0 = [10, 10, 11, 10, 7, 10, 7, 10, 7, 9, 7, 10, 7, 10, 7, 9, 7, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 1) = 1874358627467404051028069792870400 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 1 = [10, 10, 7, 10, 11, 10, 11, 10, 11, 9, 10, 7, 10, 7, 10, 5, 10, 11, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 2) = 1874358627467404051028069792870400 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 2 = [10, 10, 7, 10, 11, 10, 11, 10, 11, 9, 10, 7, 10, 7, 10, 5, 10, 11, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 3) = 511873271472479354091122422060800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 3 = [10, 7, 10, 7, 7, 10, 7, 7, 0, 5, 10, 11, 10, 10, 7, 9, 10, 7, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 4) = 511873271472479354091122422060800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 4 = [10, 7, 10, 7, 7, 10, 7, 7, 0, 5, 10, 11, 10, 10, 7, 9, 10, 7, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 5) = -6358265452527340868383186618992000 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 5 = [7, 10, 10, 6, 10, 10, 6, 11, 8, 8, 7, 7, 2, 10, 6, 6, 10, 6, 6, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 6) = -2015774055194728483495923487574400 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 6 = [10, 7, 7, 6, 7, 7, 6, 0, 2, 2, 10, 10, 8, 7, 6, 6, 7, 6, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked105 : score (Erd23Core.matrix 7 222643) = -3089702438369823187549603254643200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root105_0, root105_1, root105_2, root105_3, root105_4, root105_5, root105_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
