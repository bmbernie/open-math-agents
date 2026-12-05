import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root50_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 0) = -1542664571486502626603526263270400 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 0 = [9, 9, 10, 8, 6, 7, 5, 5, 3, 5, 6, 5, 3, 7, 5, 5, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 1) = -1721357384814792958914591527232000 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 1 = [9, 6, 10, 5, 9, 11, 8, 8, 3, 8, 6, 9, 3, 6, 1, 5, 9, 5, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 2) = -1721357384814792958914591527232000 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 2 = [6, 9, 10, 5, 9, 8, 3, 11, 8, 8, 6, 6, 1, 9, 3, 5, 9, 5, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 3) = -3467025627089962946175196030108800 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 3 = [6, 9, 7, 5, 6, 2, 1, 3, 3, 0, 9, 6, 3, 9, 8, 5, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 4) = -3467025627089962946175196030108800 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 4 = [6, 6, 2, 1, 9, 7, 5, 3, 3, 0, 9, 6, 3, 6, 5, 1, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 5) = -1542664571486502626603526263270400 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 5 = [10, 7, 5, 5, 5, 7, 5, 1, 0, 0, 9, 9, 8, 6, 5, 3, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root50_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 6931) 6) = 3504620454589479140154088712755200 := by
  have bank : codeBank (Erd23Core.matrix 7 6931) 6 = [2, 2, 1, 2, 1, 2, 2, 1, 0, 0, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked50 : score (Erd23Core.matrix 7 6931) = -9957474712193037923232538928467200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root50_0, root50_1, root50_2, root50_3, root50_4, root50_5, root50_6]
  decide +kernel

private theorem root51_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 0) = -643147289644603876822263198240000 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 0 = [9, 9, 10, 11, 6, 7, 9, 5, 8, 9, 6, 5, 8, 7, 9, 9, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 1) = -277134993120540227199689024755200 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 1 = [9, 6, 10, 7, 9, 11, 9, 8, 5, 9, 6, 9, 3, 6, 1, 5, 9, 5, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 2) = -277134993120540227199689024755200 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 2 = [6, 9, 10, 7, 9, 8, 5, 11, 9, 9, 6, 6, 1, 9, 3, 5, 9, 5, 3, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 3) = -625451277062455862786273074060800 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 3 = [6, 9, 7, 6, 6, 2, 2, 3, 4, 1, 9, 6, 3, 9, 8, 5, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 4) = -625451277062455862786273074060800 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 4 = [6, 6, 2, 2, 9, 7, 6, 3, 4, 1, 9, 6, 3, 6, 5, 1, 9, 8, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 5) = 1751029950708846543407285142144000 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 5 = [10, 7, 5, 6, 5, 7, 6, 1, 1, 1, 9, 9, 8, 6, 5, 3, 6, 3, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root51_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 39699) 6) = 66005143671326790224775630441600 := by
  have bank : codeBank (Erd23Core.matrix 7 39699) 6 = [7, 6, 5, 6, 5, 6, 6, 4, 3, 3, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked51 : score (Erd23Core.matrix 7 39699) = -631284735630422723162126623286400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root51_0, root51_1, root51_2, root51_3, root51_4, root51_5, root51_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
