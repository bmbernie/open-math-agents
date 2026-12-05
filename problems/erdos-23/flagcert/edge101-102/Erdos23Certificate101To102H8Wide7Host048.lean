import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root48_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 0) = -3997965355165324656199665062668800 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 0 = [9, 9, 11, 8, 6, 9, 5, 8, 3, 9, 6, 8, 3, 9, 5, 9, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 1) = 2227893953340919867093655908358400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 1 = [9, 6, 7, 5, 9, 9, 8, 5, 3, 6, 6, 3, 3, 1, 1, 1, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 2) = 2227893953340919867093655908358400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 2 = [6, 9, 7, 5, 9, 5, 3, 9, 8, 6, 6, 1, 1, 3, 3, 1, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 3) = 2193184560164535135421976358144000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 3 = [6, 9, 6, 5, 6, 2, 1, 4, 3, 2, 9, 3, 3, 8, 8, 4, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 4) = 2193184560164535135421976358144000 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 4 = [6, 6, 2, 1, 9, 6, 5, 4, 3, 2, 9, 3, 3, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 5) = 2464998199746874524397848648326400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 5 = [7, 6, 5, 9, 5, 6, 9, 4, 8, 8, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root48_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1050387) 6) = -3518415001482744251733484211510400 := by
  have bank : codeBank (Erd23Core.matrix 7 1050387) 6 = [2, 2, 1, 6, 1, 2, 6, 1, 5, 5, 1, 1, 3, 2, 4, 3, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked48 : score (Erd23Core.matrix 7 1050387) = 3790774870109715621495963907152000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root48_0, root48_1, root48_2, root48_3, root48_4, root48_5, root48_6]
  decide +kernel

private theorem root49_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 0) = -3430177195980801178529537867654400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 0 = [9, 9, 11, 9, 6, 9, 7, 8, 5, 10, 6, 8, 3, 9, 5, 9, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 1) = -3430177195980801178529537867654400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 1 = [9, 6, 7, 9, 9, 9, 11, 5, 8, 10, 6, 3, 8, 1, 4, 5, 5, 9, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 2) = -931701983612485873881557740953600 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 2 = [6, 9, 7, 6, 9, 5, 3, 9, 8, 6, 6, 1, 2, 3, 4, 2, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 3) = -931701983612485873881557740953600 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 3 = [6, 9, 6, 7, 6, 2, 1, 4, 3, 2, 9, 3, 5, 8, 9, 6, 5, 5, 1, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 4) = 8057416707018495619811867792102400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 4 = [6, 6, 2, 2, 9, 6, 5, 4, 3, 2, 9, 3, 4, 5, 6, 2, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 5) = 3314810051828264852483555784326400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 5 = [7, 6, 5, 10, 5, 6, 9, 4, 8, 8, 1, 1, 5, 2, 6, 5, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root49_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1115923) 6) = 3314810051828264852483555784326400 := by
  have bank : codeBank (Erd23Core.matrix 7 1115923) 6 = [6, 7, 5, 10, 1, 2, 6, 1, 5, 5, 5, 4, 8, 6, 9, 8, 2, 3, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked49 : score (Erd23Core.matrix 7 1115923) = 5963278451488451219956788143539200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root49_0, root49_1, root49_2, root49_3, root49_4, root49_5, root49_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
