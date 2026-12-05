import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root66_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 0) = -18156228776810626792381777038963456000 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 0 = [10, 11, 11, 8, 9, 9, 6, 11, 8, 8, 9, 9, 6, 11, 8, 8, 8, 4, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 1) = 35730219630111264329216989129731244800 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 1 = [10, 7, 7, 5, 9, 9, 9, 7, 5, 5, 5, 5, 7, 0, 0, 0, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 2) = 35730219630111264329216989129731244800 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 2 = [10, 7, 7, 5, 9, 9, 9, 7, 5, 5, 5, 5, 7, 0, 0, 0, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 3) = 10692033855058728869701284574629350400 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 3 = [10, 6, 6, 9, 6, 6, 9, 2, 4, 4, 8, 8, 11, 3, 8, 8, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 4) = 9586261784395523333781774983826835200 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 4 = [7, 6, 7, 5, 6, 7, 5, 5, 4, 5, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 5) = 9586261784395523333781774983826835200 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 4, 5, 2, 0, 0, 1, 2, 0, 1, 2, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root66_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263283) 6) = 3062201036380783841730662164205193600 := by
  have bank : codeBank (Erd23Core.matrix 7 263283) 6 = [2, 6, 2, 2, 6, 2, 2, 4, 4, 2, 7, 0, 0, 5, 5, 0, 5, 5, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked66 : score (Erd23Core.matrix 7 263283) = 86230968943642461245047697926987248000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root66_0, root66_1, root66_2, root66_3, root66_4, root66_5, root66_6]
  decide +kernel

private theorem root67_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 0) = 49073830052927457608908854912238118400 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 9, 8, 9, 9, 5, 11, 9, 8, 8, 5, 3, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 1) = 21739747632189988210335992257241788800 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 5, 5, 5, 5, 0, 1, 0, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 2) = 21739747632189988210335992257241788800 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 5, 5, 5, 5, 0, 1, 0, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 3) = -25005094507654298354728848682196582400 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 2, 1, 8, 8, 8, 3, 4, 3, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 4) = 21118813526184038975454394663434067200 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 4 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 9, 2, 0, 3, 1, 4, 3, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 5) = -30547651430680786738236786249113164800 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 5 = [7, 6, 7, 5, 6, 7, 5, 5, 3, 6, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root67_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 525427) 6) = -50758948056849537164506800830265312000 := by
  have bank : codeBank (Erd23Core.matrix 7 525427) 6 = [2, 2, 6, 2, 2, 6, 2, 5, 1, 6, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked67 : score (Erd23Core.matrix 7 525427) = 7360444848306850747562798328580704000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root67_0, root67_1, root67_2, root67_3, root67_4, root67_5, root67_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
