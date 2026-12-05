import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root64_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 0) = -35511026203808118414714409708711564800 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 0 = [10, 11, 11, 11, 9, 9, 9, 11, 11, 11, 9, 9, 9, 11, 11, 11, 8, 8, 8, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 1) = 36258837855173018080496513367164409600 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 1 = [10, 7, 7, 7, 9, 9, 9, 7, 7, 7, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 2) = 36258837855173018080496513367164409600 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 2 = [10, 7, 7, 7, 9, 9, 9, 7, 7, 7, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 3) = 28915157853614534449732509853366761600 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 3 = [10, 6, 6, 6, 6, 6, 6, 2, 2, 2, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 4) = -38742854224480942982178428492198371200 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 4 = [7, 6, 7, 7, 6, 7, 7, 5, 5, 7, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 5) = -38742854224480942982178428492198371200 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 5 = [7, 6, 7, 7, 6, 7, 7, 5, 5, 7, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root64_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33907) 6) = -38742854224480942982178428492198371200 := by
  have bank : codeBank (Erd23Core.matrix 7 33907) 6 = [7, 6, 7, 7, 6, 7, 7, 5, 5, 7, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked64 : score (Erd23Core.matrix 7 33907) = -50306755313290376750524158597611097600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root64_0, root64_1, root64_2, root64_3, root64_4, root64_5, root64_6]
  decide +kernel

private theorem root65_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 0) = 15103640465448828404788999455320880000 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 0 = [10, 11, 11, 9, 9, 9, 7, 11, 9, 9, 9, 9, 5, 11, 8, 8, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 1) = -35866915971305871292454713724780601600 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 1 = [10, 7, 7, 9, 9, 9, 11, 7, 9, 9, 5, 5, 9, 0, 3, 3, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 2) = 7547740760124922614533734231107734400 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 2 = [10, 7, 7, 6, 9, 9, 8, 7, 5, 5, 5, 5, 6, 0, 1, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 3) = -7884478567250722297073228905674892800 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 3 = [10, 6, 6, 7, 6, 6, 5, 2, 1, 1, 8, 8, 9, 3, 5, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 4) = -12645543516496150030569772930036080000 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 4 = [7, 6, 7, 6, 6, 7, 5, 5, 3, 5, 2, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 5) = -12645543516496150030569772930036080000 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 5 = [7, 6, 7, 6, 6, 7, 5, 5, 3, 5, 2, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root65_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66675) 6) = -51578296632148310852101595405470108800 := by
  have bank : codeBank (Erd23Core.matrix 7 66675) 6 = [6, 7, 6, 6, 2, 2, 2, 1, 1, 2, 6, 3, 3, 5, 5, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked65 : score (Erd23Core.matrix 7 66675) = -97969396978123453483446350209569148800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root65_0, root65_1, root65_2, root65_3, root65_4, root65_5, root65_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
