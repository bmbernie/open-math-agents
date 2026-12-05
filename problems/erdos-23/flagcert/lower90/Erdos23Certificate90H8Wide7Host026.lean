import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root26_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 0) = -128933135493811590577731981443712000 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 0 = [11, 9, 9, 9, 9, 9, 8, 7, 5, 5, 8, 8, 9, 3, 5, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 1) = 121560379075256423489800134509433600 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 1 = [7, 9, 9, 6, 9, 9, 5, 11, 8, 8, 3, 3, 1, 8, 4, 4, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 2) = 132216008863635406014745085762054400 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 2 = [7, 6, 6, 9, 5, 5, 9, 3, 8, 8, 1, 1, 3, 2, 4, 4, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 3) = 55463251443139918044689943798662400 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 3 = [7, 6, 6, 5, 5, 5, 6, 3, 3, 3, 1, 1, 1, 2, 1, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 4) = -80416601147123431021449721607011200 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 4 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 5) = -80416601147123431021449721607011200 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 5 = [6, 6, 7, 5, 2, 1, 2, 1, 1, 0, 3, 5, 4, 5, 3, 5, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root26_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133259) 6) = -105307033918164628904349106038681600 := by
  have bank : codeBank (Erd23Core.matrix 7 133259) 6 = [6, 2, 2, 2, 6, 5, 5, 1, 1, 0, 3, 4, 4, 1, 1, 2, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked26 : score (Erd23Core.matrix 7 133259) = -85833732324191333975745366626265600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root26_0, root26_1, root26_2, root26_3, root26_4, root26_5, root26_6]
  decide +kernel

private theorem root27_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 0) = -60155112477125706021846712736380800 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 0 = [11, 9, 9, 8, 9, 8, 8, 5, 5, 3, 8, 9, 8, 5, 3, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 1) = 43768718700349928132308394605795200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 1 = [7, 9, 6, 5, 9, 5, 5, 8, 8, 3, 3, 1, 0, 4, 3, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 2) = 43768718700349928132308394605795200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 2 = [7, 6, 9, 5, 5, 9, 5, 8, 3, 8, 1, 3, 0, 4, 1, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 3) = 4082617130370866939949304361616000 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 3 = [7, 6, 5, 5, 5, 6, 5, 3, 3, 3, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 4) = -51903317394657618154686860472633600 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 4 = [6, 6, 5, 5, 2, 2, 1, 1, 1, 0, 3, 4, 3, 3, 3, 3, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 5) = -51903317394657618154686860472633600 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 1, 0, 3, 4, 3, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root27_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4235) 6) = 42821087627081898601525034104867200 := by
  have bank : codeBank (Erd23Core.matrix 7 4235) 6 = [2, 2, 2, 1, 2, 1, 2, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked27 : score (Erd23Core.matrix 7 4235) = -29520605108288320525129306003574400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root27_0, root27_1, root27_2, root27_3, root27_4, root27_5, root27_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
