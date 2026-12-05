import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root48_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 0) = -35478630658311407285503648630192272000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 0 = [9, 9, 11, 8, 6, 9, 5, 8, 3, 9, 6, 8, 3, 9, 5, 9, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 1) = -1292522747954533471282508839917187200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 1 = [9, 6, 7, 5, 9, 9, 8, 5, 3, 6, 6, 3, 3, 1, 1, 1, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 2) = -1292522747954533471282508839917187200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 2 = [6, 9, 7, 5, 9, 5, 3, 9, 8, 6, 6, 1, 1, 3, 3, 1, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 3) = -6073551754260430433237640126002764800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 3 = [6, 9, 6, 5, 6, 2, 1, 4, 3, 2, 9, 3, 3, 8, 8, 4, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 4) = -6073551754260430433237640126002764800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 4 = [6, 6, 2, 1, 9, 6, 5, 4, 3, 2, 9, 3, 3, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 5) = -10880284614055472523128500652347497600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 5 = [7, 6, 5, 9, 5, 6, 9, 4, 8, 8, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 6) = -28949729616581184248912868542330736000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 6 = [2, 2, 1, 6, 1, 2, 6, 1, 5, 5, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked48 : score (Erd23Core.matrix 7 1050387) = -90040793893377991866585315756710409600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root48_0, root48_1, root48_2, root48_3, root48_4, root48_5, root48_6]
  decide +kernel

private theorem root49_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 0) = -3077580892612523189759356076352057600 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 0 = [9, 9, 11, 9, 6, 9, 7, 8, 5, 10, 6, 8, 3, 9, 5, 9, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 1) = -3077580892612523189759356076352057600 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 1 = [9, 6, 7, 9, 9, 9, 11, 5, 8, 10, 6, 3, 8, 1, 4, 5, 5, 9, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 2) = 8400440199723032323875631389789110400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 2 = [6, 9, 7, 6, 9, 5, 3, 9, 8, 6, 6, 1, 2, 3, 4, 2, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 3) = 8400440199723032323875631389789110400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 3 = [6, 9, 6, 7, 6, 2, 1, 4, 3, 2, 9, 3, 5, 8, 9, 6, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 4) = 49988800519206587293067332858409702400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 4 = [6, 6, 2, 2, 9, 6, 5, 4, 3, 2, 9, 3, 4, 5, 6, 2, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 5) = 21819225891822800926778738898835536000 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 5 = [7, 6, 5, 10, 5, 6, 9, 4, 8, 8, 1, 1, 5, 2, 6, 5, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 6) = 21819225891822800926778738898835536000 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 6 = [6, 7, 5, 10, 1, 2, 6, 1, 5, 5, 5, 4, 8, 6, 9, 8, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked49 : score (Erd23Core.matrix 7 1115923) = 104272970917073207414857361282954880000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root49_0, root49_1, root49_2, root49_3, root49_4, root49_5, root49_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
