import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root20_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 0) = 120553994967825460697665335126662400 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 0 = [11, 11, 9, 8, 11, 9, 8, 9, 8, 5, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 1) = 61911079210311136732295968167676800 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 1 = [7, 7, 9, 5, 7, 9, 5, 9, 5, 8, 0, 3, 0, 3, 0, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 2) = -16185579493807901650445359937827200 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 2 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 3) = -16185579493807901650445359937827200 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 3 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 4) = -16185579493807901650445359937827200 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 4 = [7, 7, 6, 5, 7, 5, 5, 5, 5, 3, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 5) = -23032976620603778248247386847164800 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 5 = [6, 6, 6, 5, 2, 2, 1, 2, 1, 1, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root20_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2123) 6) = -57414336398323825598260130504880000 := by
  have bank : codeBank (Erd23Core.matrix 7 2123) 6 = [2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked20 : score (Erd23Core.matrix 7 2123) = 53461022677785288632117706128812800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root20_0, root20_1, root20_2, root20_3, root20_4, root20_5, root20_6]
  decide +kernel

private theorem root21_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 0) = -776543162215180122495999296267529600 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 0 = [11, 11, 9, 9, 11, 9, 9, 9, 9, 7, 11, 8, 8, 8, 8, 3, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 1) = -694217407084323356467637313355353600 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 1 = [7, 7, 9, 9, 7, 9, 9, 9, 9, 11, 0, 3, 3, 3, 3, 8, 3, 3, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 2) = -35484821328340356181269080372352000 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 2 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 3) = -35484821328340356181269080372352000 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 3 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 4) = -35484821328340356181269080372352000 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 4 = [7, 7, 6, 6, 7, 5, 5, 5, 5, 3, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 5) = -4738441518894185640507043791763200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 5 = [6, 6, 6, 7, 2, 2, 1, 2, 1, 1, 3, 3, 5, 3, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root21_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 67659) 6) = -4738441518894185640507043791763200 := by
  have bank : codeBank (Erd23Core.matrix 7 67659) 6 = [6, 6, 6, 7, 2, 2, 1, 2, 1, 1, 3, 3, 5, 3, 5, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked21 : score (Erd23Core.matrix 7 67659) = -1586691916322312918788457938323465600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root21_0, root21_1, root21_2, root21_3, root21_4, root21_5, root21_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
