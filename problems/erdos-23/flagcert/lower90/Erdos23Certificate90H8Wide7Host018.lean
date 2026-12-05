import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root18_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 0) = 134776040561003294916625524966912000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 0 = [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 1) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 1 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 2) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 2 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 3) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 3 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 4) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 4 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 5) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 5 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root18_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33867) 6) = 468833928521940601239067044214464000 := by
  have bank : codeBank (Erd23Core.matrix 7 33867) 6 = [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked18 : score (Erd23Core.matrix 7 33867) = 2947779611692646902351027790253696000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root18_0, root18_1, root18_2, root18_3, root18_4, root18_5, root18_6]
  decide +kernel

private theorem root19_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 0) = -103575258825587758904505925199500800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 0 = [11, 11, 11, 9, 11, 11, 9, 11, 9, 9, 11, 11, 8, 11, 8, 8, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 1) = 131968383254758230039554507512761600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 1 = [7, 7, 7, 9, 7, 7, 9, 7, 9, 9, 0, 0, 3, 0, 3, 3, 0, 3, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 2) = 46798508027709872372397628257580800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 2 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 3) = 46798508027709872372397628257580800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 3 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 4) = 46798508027709872372397628257580800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 4 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 5) = 46798508027709872372397628257580800 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 5 = [7, 7, 7, 6, 7, 7, 5, 7, 5, 5, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root19_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66635) 6) = -34612762357600739669268430564953600 := by
  have bank : codeBank (Erd23Core.matrix 7 66635) 6 = [6, 6, 6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked19 : score (Erd23Core.matrix 7 66635) = 180974394182409220955370664778630400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root19_0, root19_1, root19_2, root19_3, root19_4, root19_5, root19_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
