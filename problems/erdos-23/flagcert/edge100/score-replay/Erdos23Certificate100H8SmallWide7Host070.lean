import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root70_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 0) = -18423009318783503896754017163511427200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 0 = [10, 11, 9, 9, 9, 7, 5, 9, 8, 5, 9, 5, 7, 8, 9, 5, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 1) = 2439554705892904002472459921816454400 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 1 = [10, 7, 9, 6, 9, 11, 8, 9, 5, 8, 5, 9, 6, 3, 1, 4, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 2) = 2439554705892904002472459921816454400 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 2 = [10, 7, 6, 9, 9, 8, 11, 5, 9, 8, 5, 6, 9, 1, 3, 4, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 3) = -46519378131233482156748227704171552000 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 3 = [10, 6, 7, 5, 6, 5, 7, 1, 1, 0, 8, 9, 9, 5, 3, 5, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 4) = -36942515252987000032069278393468844800 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 4 = [7, 6, 6, 5, 6, 5, 6, 3, 3, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 5) = -18921127301546730290918929601809603200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 5 = [6, 7, 6, 5, 2, 2, 2, 1, 0, 1, 6, 3, 4, 5, 5, 3, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root70_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133235) 6) = -18921127301546730290918929601809603200 := by
  have bank : codeBank (Erd23Core.matrix 7 133235) 6 = [6, 2, 2, 2, 7, 6, 5, 1, 0, 1, 6, 3, 4, 1, 2, 1, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked70 : score (Erd23Core.matrix 7 133235) = -134848047894311638662464462621138121600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root70_0, root70_1, root70_2, root70_3, root70_4, root70_5, root70_6]
  decide +kernel

private theorem root71_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 0) = -21508201260711406250984896669719417600 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 0 = [10, 11, 9, 8, 9, 7, 5, 9, 9, 5, 9, 5, 5, 8, 9, 3, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 1) = -29564132177621622281393104925351731200 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 1 = [10, 7, 9, 5, 9, 11, 8, 9, 6, 8, 5, 9, 5, 3, 1, 3, 8, 4, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 2) = 12627472812741577048446705530952892800 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 2 = [10, 7, 6, 5, 9, 8, 8, 5, 6, 3, 5, 6, 5, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 3) = 23424398124144142137241253283621331200 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 3 = [10, 6, 7, 5, 6, 5, 5, 1, 2, 0, 8, 9, 8, 5, 4, 5, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 4) = -2064310525129670873054209747455811200 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 4 = [7, 6, 6, 9, 6, 5, 9, 3, 8, 8, 2, 1, 3, 2, 4, 4, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 5) = -28813184860286156662724940975341376000 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 5 = [6, 7, 6, 5, 2, 2, 1, 1, 0, 2, 6, 3, 3, 5, 5, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root71_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526451) 6) = -18468834482767597638866431279268140800 := by
  have bank : codeBank (Erd23Core.matrix 7 526451) 6 = [2, 2, 6, 2, 2, 6, 1, 5, 0, 5, 2, 3, 1, 4, 2, 4, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked71 : score (Erd23Core.matrix 7 526451) = -64366792369630734521335624782562252800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root71_0, root71_1, root71_2, root71_3, root71_4, root71_5, root71_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
