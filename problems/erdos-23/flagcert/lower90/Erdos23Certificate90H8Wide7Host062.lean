import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root62_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 0) = 47748318052534581017262544665724800 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 0 = [10, 11, 8, 8, 9, 5, 5, 8, 8, 3, 9, 5, 5, 8, 8, 3, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 1) = -117990558871149127216232732687164800 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 1 = [10, 7, 5, 5, 9, 8, 8, 5, 5, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 2) = -117990558871149127216232732687164800 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 2 = [10, 7, 5, 5, 9, 8, 8, 5, 5, 3, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 3) = 67582914715719308711090020902566400 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 3 = [10, 6, 5, 5, 6, 5, 5, 1, 1, 0, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 4) = -85688254633368727158446753148038400 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 4 = [7, 6, 5, 5, 6, 5, 5, 3, 3, 3, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 5) = 35569838183981411052895885978291200 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 5 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root62_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 115) 6) = 35569838183981411052895885978291200 := by
  have bank : codeBank (Erd23Core.matrix 7 115) 6 = [2, 2, 2, 1, 2, 2, 1, 1, 0, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked62 : score (Erd23Core.matrix 7 115) = -135198463239450269756767880997494400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root62_0, root62_1, root62_2, root62_3, root62_4, root62_5, root62_6]
  decide +kernel

private theorem root63_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 0) = -177540978561904233727476748279603200 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 8, 8, 9, 9, 5, 11, 8, 8, 8, 3, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 1) = -39928677976588895371698483852604800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 5, 5, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 2) = -39928677976588895371698483852604800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 5, 5, 5, 5, 5, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 3) = 170587758871375459461761293800604800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 1, 1, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 4) = -83281809881675820352656729975148800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 4 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 5, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 5) = -83281809881675820352656729975148800 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 5, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root63_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1139) 6) = -32079347063682554859052782411043200 := by
  have bank : codeBank (Erd23Core.matrix 7 1139) 6 = [2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked63 : score (Erd23Core.matrix 7 1139) = -285453542470740760573478664545548800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root63_0, root63_1, root63_2, root63_3, root63_4, root63_5, root63_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
