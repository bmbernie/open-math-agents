import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root94_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 0) = 2689025630295809202085634976691200 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 0 = [10, 10, 10, 11, 7, 7, 9, 7, 9, 9, 7, 7, 9, 7, 9, 9, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 1) = 1856150721654710257725151399257600 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 1 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 2) = 1856150721654710257725151399257600 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 2 = [10, 10, 10, 7, 11, 11, 9, 11, 9, 9, 10, 10, 5, 10, 5, 5, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 3) = -4034809688348531718529152267110400 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 3 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 4) = -4034809688348531718529152267110400 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 4 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 5) = -4034809688348531718529152267110400 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 5 = [10, 7, 7, 6, 7, 7, 6, 0, 1, 1, 10, 10, 8, 7, 5, 5, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root94_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39347) 6) = -283662433911390870027009436272000 := by
  have bank : codeBank (Erd23Core.matrix 7 39347) 6 = [7, 6, 6, 6, 6, 6, 6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked94 : score (Erd23Core.matrix 7 39347) = -5986764425351756308078528462396800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root94_0, root94_1, root94_2, root94_3, root94_4, root94_5, root94_6]
  decide +kernel

private theorem root95_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 0) = 787381672526761785810548753203200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 0 = [10, 10, 10, 9, 7, 7, 7, 7, 7, 7, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 1) = -2742754994293150876382202665836800 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 1 = [10, 10, 10, 9, 11, 11, 11, 11, 11, 11, 10, 10, 9, 10, 9, 9, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 2) = -2311052287430581530338896560921600 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 2 = [10, 10, 10, 6, 11, 11, 8, 11, 8, 8, 10, 10, 6, 10, 6, 6, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 3) = 787381672526761785810548753203200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 3 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 4) = 787381672526761785810548753203200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 4 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 5) = 787381672526761785810548753203200 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 5 = [10, 7, 7, 7, 7, 7, 5, 0, 0, 0, 10, 10, 9, 7, 7, 7, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root95_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 72115) 6) = -3211066107570213034612575575500800 := by
  have bank : codeBank (Erd23Core.matrix 7 72115) 6 = [6, 7, 7, 7, 2, 2, 2, 0, 0, 0, 6, 6, 6, 7, 7, 7, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked95 : score (Erd23Core.matrix 7 72115) = -5115346699186898298091479789446400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root95_0, root95_1, root95_2, root95_3, root95_4, root95_5, root95_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
