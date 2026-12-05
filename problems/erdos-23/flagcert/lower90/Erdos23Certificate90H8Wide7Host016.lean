import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root16_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 0) = 1192035844173022224322348373226393600 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 0 = [11, 11, 8, 8, 11, 8, 8, 8, 8, 3, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 1) = 87948236188690111649941185855888000 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 1 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 2) = 87948236188690111649941185855888000 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 2 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 3) = 87948236188690111649941185855888000 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 3 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 4) = 87948236188690111649941185855888000 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 4 = [7, 7, 5, 5, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 5) = -82414004487166263527193675964204800 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 5 = [2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root16_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 75) 6) = -82414004487166263527193675964204800 := by
  have bank : codeBank (Erd23Core.matrix 7 75) 6 = [2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked16 : score (Erd23Core.matrix 7 75) = 1379000779953450143867725764721536000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root16_0, root16_1, root16_2, root16_3, root16_4, root16_5, root16_6]
  decide +kernel

private theorem root17_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 0) = 189454971539243291485837199972544000 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 0 = [11, 11, 11, 8, 11, 11, 8, 11, 8, 8, 11, 11, 8, 11, 8, 8, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 1) = 261548335734708859351949914141939200 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 1 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 2) = 261548335734708859351949914141939200 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 2 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 3) = 261548335734708859351949914141939200 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 3 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 4) = 261548335734708859351949914141939200 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 4 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 5) = 261548335734708859351949914141939200 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 5 = [7, 7, 7, 5, 7, 7, 5, 7, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root17_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1099) 6) = -38638761354770873828724626154336000 := by
  have bank : codeBank (Erd23Core.matrix 7 1099) 6 = [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked17 : score (Erd23Core.matrix 7 1099) = 1458557888858016714416862144527904000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root17_0, root17_1, root17_2, root17_3, root17_4, root17_5, root17_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
