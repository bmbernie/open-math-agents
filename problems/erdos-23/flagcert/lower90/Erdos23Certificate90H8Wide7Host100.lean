import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root100_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 0) = -236771051924355922895200887513628800 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 0 = [10, 10, 11, 8, 7, 10, 5, 9, 6, 8, 7, 10, 5, 9, 6, 8, 5, 1, 5, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 1) = 15232233047251939617912481302912000 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 1 = [10, 10, 7, 5, 11, 10, 8, 9, 9, 5, 10, 7, 5, 5, 7, 0, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 2) = 15232233047251939617912481302912000 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 2 = [10, 10, 7, 5, 11, 10, 8, 9, 9, 5, 10, 7, 5, 5, 7, 0, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 3) = -236771051924355922895200887513628800 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 3 = [10, 7, 10, 5, 7, 10, 5, 5, 1, 5, 10, 11, 8, 9, 6, 8, 9, 6, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 4) = -551825458377574464242613452133273600 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 4 = [10, 7, 6, 9, 7, 6, 9, 2, 3, 4, 10, 8, 11, 6, 9, 8, 6, 9, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 5) = 115381860606916273525584118742236800 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 5 = [7, 10, 6, 5, 10, 6, 5, 8, 8, 4, 7, 2, 0, 6, 5, 2, 6, 5, 2, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root100_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 533939) 6) = -54091618110021328810285557788928000 := by
  have bank : codeBank (Erd23Core.matrix 7 533939) 6 = [2, 2, 6, 2, 2, 6, 2, 3, 2, 4, 2, 7, 0, 6, 2, 5, 6, 2, 5, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked100 : score (Erd23Core.matrix 7 533939) = -933612853634887486081891703601398400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root100_0, root100_1, root100_2, root100_3, root100_4, root100_5, root100_6]
  decide +kernel

private theorem root101_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 0) = 267194808700236350931535895268172800 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 0 = [10, 10, 11, 11, 7, 10, 9, 9, 10, 11, 7, 10, 9, 9, 10, 11, 5, 5, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 1) = -97816549536201036160198276648473600 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 1 = [10, 10, 7, 7, 11, 10, 9, 9, 10, 7, 10, 7, 5, 5, 7, 0, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 2) = -97816549536201036160198276648473600 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 2 = [10, 10, 7, 7, 11, 10, 9, 9, 10, 7, 10, 7, 5, 5, 7, 0, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 3) = -258775837433031188534422230737280000 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 3 = [10, 7, 10, 6, 7, 10, 6, 5, 2, 6, 10, 11, 8, 9, 6, 8, 9, 6, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 4) = -258775837433031188534422230737280000 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 4 = [10, 7, 6, 10, 7, 6, 10, 2, 5, 6, 10, 8, 11, 6, 9, 8, 6, 9, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 5) = -43367978149263547227763382516803200 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 5 = [7, 10, 6, 7, 10, 6, 7, 8, 9, 6, 7, 2, 0, 6, 5, 2, 6, 5, 2, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root101_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 566707) 6) = -43367978149263547227763382516803200 := by
  have bank : codeBank (Erd23Core.matrix 7 566707) 6 = [7, 6, 10, 7, 6, 10, 7, 8, 6, 9, 2, 7, 0, 6, 2, 5, 6, 2, 5, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked101 : score (Erd23Core.matrix 7 566707) = -532725921536755192913231884536940800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root101_0, root101_1, root101_2, root101_3, root101_4, root101_5, root101_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
