import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root28_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 0) = -6468229710380961804990429940665600 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 0 = [11, 9, 9, 8, 9, 8, 9, 5, 5, 3, 8, 9, 9, 5, 3, 5, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 1) = 773699366404009606025495865542400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 1 = [7, 9, 6, 5, 9, 5, 6, 8, 8, 3, 3, 1, 1, 4, 3, 1, 3, 4, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 2) = 773699366404009606025495865542400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 2 = [7, 6, 9, 5, 5, 9, 6, 8, 3, 8, 1, 3, 1, 4, 1, 3, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 3) = 773699366404009606025495865542400 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 3 = [7, 6, 5, 9, 5, 6, 9, 3, 8, 8, 1, 1, 3, 1, 4, 3, 1, 3, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 4) = -4373642890378645341702794150832000 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 4 = [6, 6, 5, 5, 2, 2, 1, 1, 2, 0, 3, 4, 3, 3, 4, 3, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 5) = -4373642890378645341702794150832000 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root28_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 266379) 6) = -4373642890378645341702794150832000 := by
  have bank : codeBank (Erd23Core.matrix 7 266379) 6 = [2, 6, 2, 1, 6, 1, 2, 5, 5, 0, 3, 1, 1, 4, 3, 1, 3, 4, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked28 : score (Erd23Core.matrix 7 266379) = -17268060282304869012022324796534400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root28_0, root28_1, root28_2, root28_3, root28_4, root28_5, root28_6]
  decide +kernel

private theorem root29_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 0) = -3944235967707130914927923492832000 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 0 = [11, 9, 9, 8, 9, 8, 8, 5, 6, 3, 8, 9, 8, 5, 4, 5, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 1) = 251790034950931410964233221356800 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 1 = [7, 9, 6, 5, 9, 5, 5, 8, 9, 3, 3, 1, 0, 4, 5, 1, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 2) = 710599747071609491625409919068800 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 2 = [7, 6, 9, 5, 5, 9, 5, 8, 4, 8, 1, 3, 0, 4, 2, 3, 3, 1, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 3) = 347489970043393012444219836086400 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 3 = [7, 6, 5, 5, 5, 6, 5, 3, 4, 3, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 4) = 5273333021715896215345485623328000 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 4 = [6, 6, 5, 9, 2, 2, 4, 1, 4, 3, 3, 4, 8, 3, 8, 8, 1, 3, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 5) = -1509337216703734872781304154038400 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 5 = [6, 2, 2, 1, 6, 5, 5, 1, 1, 1, 3, 4, 3, 1, 0, 2, 3, 3, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root29_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 528523) 6) = -1815706955360355095828189700115200 := by
  have bank : codeBank (Erd23Core.matrix 7 528523) 6 = [2, 2, 6, 1, 2, 4, 2, 4, 1, 3, 0, 5, 1, 5, 0, 5, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked29 : score (Erd23Core.matrix 7 528523) = -686067365989390753158068747145600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root29_0, root29_1, root29_2, root29_3, root29_4, root29_5, root29_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
