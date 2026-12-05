import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root88_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 0) = -2681250998981371724650440028301308800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 0 = [10, 10, 11, 8, 7, 9, 5, 9, 5, 9, 7, 9, 5, 9, 5, 9, 3, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 1) = -51190933596346088300790515272025203200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 1 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 2) = -51190933596346088300790515272025203200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 2 = [10, 10, 7, 5, 11, 9, 8, 9, 8, 6, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 3) = 36235956468991140821944927351400745600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 3 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 4) = 36235956468991140821944927351400745600 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 0, 2, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 5) = -18695355633524791867514407696561219200 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 5 = [7, 6, 6, 9, 6, 6, 9, 3, 8, 8, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root88_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050035) 6) = -10617457186124749287430696618934832000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050035) 6 = [2, 2, 2, 6, 2, 2, 6, 0, 5, 5, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked88 : score (Erd23Core.matrix 7 1050035) = -61904018073340807837286720185046275200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root88_0, root88_1, root88_2, root88_3, root88_4, root88_5, root88_6]
  decide +kernel

private theorem root89_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 0) = 9577711989562662987436056112186982400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 0 = [10, 10, 9, 8, 7, 7, 5, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 1) = 7021429022669042428864536424606963200 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 1 = [10, 10, 9, 5, 11, 11, 8, 11, 8, 8, 10, 9, 5, 9, 5, 3, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 2) = 63689813588807468102869868632577846400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 2 = [10, 10, 6, 5, 11, 8, 8, 8, 8, 3, 10, 6, 5, 6, 5, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 3) = 9577711989562662987436056112186982400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 3 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 4) = 9577711989562662987436056112186982400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 4 = [10, 7, 7, 5, 7, 5, 5, 0, 0, 0, 10, 9, 8, 7, 5, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 5) = -28379135887508190994604460010924070400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 5 = [6, 7, 7, 5, 2, 2, 1, 0, 0, 0, 6, 6, 3, 7, 5, 5, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root89_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2483) 6) = 10537042524088420309502401834429094400 := by
  have bank : codeBank (Erd23Core.matrix 7 2483) 6 = [2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked89 : score (Erd23Core.matrix 7 2483) = 81602285216744728808940515217250780800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root89_0, root89_1, root89_2, root89_3, root89_4, root89_5, root89_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
