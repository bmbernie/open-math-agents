import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root66_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 0) = -245163897299667450404048661992217600 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 0 = [10, 11, 11, 8, 9, 9, 6, 11, 8, 8, 9, 9, 6, 11, 8, 8, 8, 4, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 1) = 227487115615110540925826113420320000 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 1 = [10, 7, 7, 5, 9, 9, 9, 7, 5, 5, 5, 5, 7, 0, 0, 0, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 2) = 227487115615110540925826113420320000 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 2 = [10, 7, 7, 5, 9, 9, 9, 7, 5, 5, 5, 5, 7, 0, 0, 0, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 3) = -221578033510357174648740923464838400 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 3 = [10, 6, 6, 9, 6, 6, 9, 2, 4, 4, 8, 8, 11, 3, 8, 8, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 4) = -8644009887393810092688742407590400 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 4 = [7, 6, 7, 5, 6, 7, 5, 5, 4, 5, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 5) = -8644009887393810092688742407590400 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 4, 5, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 6) = 106706559499330379639329244717136000 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 6 = [2, 6, 2, 2, 6, 2, 2, 4, 4, 2, 7, 0, 0, 5, 5, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked66 : score (Erd23Core.matrix 7 263283) = 77650840144739216252814401285539200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root66_0, root66_1, root66_2, root66_3, root66_4, root66_5, root66_6]
  decide +kernel

private theorem root67_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 0) = 41340518269717752621616873467628800 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 9, 8, 9, 9, 5, 11, 9, 8, 8, 5, 3, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 1) = 74880665811835220773174094571600000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 5, 5, 5, 5, 0, 1, 0, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 2) = 74880665811835220773174094571600000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 5, 5, 5, 5, 0, 1, 0, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 3) = 82194552207791925234858630838656000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 2, 1, 8, 8, 8, 3, 4, 3, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 4) = 55678898849526609050982159416275200 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 4 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 9, 2, 0, 3, 1, 4, 3, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 5) = -84336635554130823343911207719712000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 6, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 6) = -2017150792164752462630146028448000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 6 = [2, 2, 6, 2, 2, 6, 2, 5, 1, 6, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked67 : score (Erd23Core.matrix 7 525427) = 242621514604411152647264499117600000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root67_0, root67_1, root67_2, root67_3, root67_4, root67_5, root67_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
