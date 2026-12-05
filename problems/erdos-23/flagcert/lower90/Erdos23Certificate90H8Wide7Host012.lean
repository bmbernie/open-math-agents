import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root12_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 0) = -48859819117350503199858306384768000 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 0 = [4, 8, 5, 3, 8, 5, 3, 9, 9, 5, 4, 1, 1, 3, 5, 0, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 1) = 300359139137135568728795128146220800 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 1 = [4, 5, 8, 3, 5, 8, 3, 9, 6, 8, 1, 4, 1, 3, 1, 3, 3, 1, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 2) = -104283558824936556475367257574736000 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 2 = [4, 2, 2, 1, 4, 3, 3, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 3) = -104283558824936556475367257574736000 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 3 = [4, 2, 2, 1, 4, 3, 3, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 4) = 300359139137135568728795128146220800 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 4 = [5, 5, 6, 9, 4, 3, 8, 3, 8, 8, 1, 1, 3, 1, 3, 4, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 5) = -97355107594239230154894246168566400 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 5 = [5, 5, 6, 5, 1, 1, 0, 1, 0, 2, 4, 3, 3, 3, 3, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 6) = -97355107594239230154894246168566400 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 6 = [1, 1, 6, 2, 1, 5, 0, 5, 0, 5, 1, 3, 1, 3, 1, 4, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked12 : score (Erd23Core.matrix 7 526433) = 148581126318569060997208942421068800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root12_0, root12_1, root12_2, root12_3, root12_4, root12_5, root12_6]
  decide +kernel

private theorem root13_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 0) = -89372343177992975189778905590281600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 0 = [4, 8, 4, 3, 8, 3, 3, 8, 8, 3, 4, 2, 1, 4, 3, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 1) = 57123356592564053358200249334364800 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 1 = [4, 5, 4, 3, 5, 3, 3, 5, 5, 3, 1, 2, 1, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 2) = -89372343177992975189778905590281600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 2 = [4, 2, 4, 1, 4, 8, 3, 4, 1, 3, 3, 8, 3, 3, 0, 3, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 3) = 57123356592564053358200249334364800 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 3 = [4, 2, 1, 1, 4, 5, 3, 1, 1, 0, 3, 5, 3, 0, 0, 0, 5, 3, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 4) = 57123356592564053358200249334364800 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 4 = [5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 1, 1, 0, 0, 0, 0, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 5) = 57123356592564053358200249334364800 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 5 = [4, 1, 2, 1, 5, 4, 3, 1, 0, 1, 5, 3, 3, 0, 0, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 6) = 36866068492584772233924054273504000 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 6 = [1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked13 : score (Erd23Core.matrix 7 4193) = 86614808506855035287167240430400000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root13_0, root13_1, root13_2, root13_3, root13_4, root13_5, root13_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
