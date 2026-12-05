import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root70_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 0) = 81217368425414431552869803336860800 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 0 = [10, 11, 9, 9, 9, 7, 5, 9, 8, 5, 9, 5, 7, 8, 9, 5, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 1) = 62298060685512570070339257792691200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 1 = [10, 7, 9, 6, 9, 11, 8, 9, 5, 8, 5, 9, 6, 3, 1, 4, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 2) = 62298060685512570070339257792691200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 2 = [10, 7, 6, 9, 9, 8, 11, 5, 9, 8, 5, 6, 9, 1, 3, 4, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 3) = -169333740716459454486686319619219200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 3 = [10, 6, 7, 5, 6, 5, 7, 1, 1, 0, 8, 9, 9, 5, 3, 5, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 4) = 72386676434574197277970571461555200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 4 = [7, 6, 6, 5, 6, 5, 6, 3, 3, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 5) = -76364773505537417773088923052438400 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 5 = [6, 7, 6, 5, 2, 2, 2, 1, 0, 1, 6, 3, 4, 5, 5, 3, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 6) = -76364773505537417773088923052438400 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 6 = [6, 2, 2, 2, 7, 6, 5, 1, 0, 1, 6, 3, 4, 1, 2, 1, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked70 : score (Erd23Core.matrix 7 133235) = -43863121496520521061345275340297600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root70_0, root70_1, root70_2, root70_3, root70_4, root70_5, root70_6]
  decide +kernel

private theorem root71_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 0) = 21944354138604294487523861715302400 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 0 = [10, 11, 9, 8, 9, 7, 5, 9, 9, 5, 9, 5, 5, 8, 9, 3, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 1) = -148225510885240164745555831659168000 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 1 = [10, 7, 9, 5, 9, 11, 8, 9, 6, 8, 5, 9, 5, 3, 1, 3, 8, 4, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 2) = 56386139069747310661951240245148800 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 2 = [10, 7, 6, 5, 9, 8, 8, 5, 6, 3, 5, 6, 5, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 3) = 99331314589136911929391819710835200 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 3 = [10, 6, 7, 5, 6, 5, 5, 1, 2, 0, 8, 9, 8, 5, 4, 5, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 4) = -55406867938347497564164387153276800 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 4 = [7, 6, 6, 9, 6, 5, 9, 3, 8, 8, 2, 1, 3, 2, 4, 4, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 5) = -44005609993458734292649695782803200 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 5 = [6, 7, 6, 5, 2, 2, 1, 1, 0, 2, 6, 3, 3, 5, 5, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 6) = -79912839948502563949540174412832000 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 6 = [2, 2, 6, 2, 2, 6, 1, 5, 0, 5, 2, 3, 1, 4, 2, 4, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked71 : score (Erd23Core.matrix 7 526451) = -149889020968060443473043167336793600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root71_0, root71_1, root71_2, root71_3, root71_4, root71_5, root71_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
