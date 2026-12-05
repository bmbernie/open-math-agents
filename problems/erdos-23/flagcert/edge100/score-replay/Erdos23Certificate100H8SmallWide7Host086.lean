import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root86_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 0) = 2771946105868858823446090236777936000 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 0 = [10, 10, 11, 9, 7, 9, 7, 9, 7, 9, 7, 9, 5, 9, 5, 8, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 1) = 37781591116720359530813906231767958400 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 1 = [10, 10, 7, 9, 11, 9, 11, 9, 11, 9, 10, 5, 9, 5, 9, 3, 8, 11, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 2) = 7578901885851815502783314271769689600 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 2 = [10, 10, 7, 6, 11, 9, 8, 9, 8, 5, 10, 5, 6, 5, 6, 1, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 3) = -6357209394808100723374351537155705600 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 3 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 1, 10, 8, 9, 5, 7, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 4) = -6357209394808100723374351537155705600 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 4 = [10, 7, 6, 7, 7, 6, 5, 1, 0, 1, 10, 8, 9, 5, 7, 5, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 5) = -45245452076019859772098714202694230400 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 5 = [7, 6, 6, 6, 6, 6, 5, 3, 3, 3, 2, 2, 1, 2, 2, 2, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root86_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 66995) 6) = -43227192406853510029300965501886531200 := by
  have bank : codeBank (Erd23Core.matrix 7 66995) 6 = [6, 7, 7, 6, 2, 2, 2, 0, 1, 1, 6, 6, 3, 7, 5, 5, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked86 : score (Erd23Core.matrix 7 66995) = -53054624164048537391105072038576588800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root86_0, root86_1, root86_2, root86_3, root86_4, root86_5, root86_6]
  decide +kernel

private theorem root87_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 0) = -39329983906942469500085094832652265600 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 0 = [10, 10, 11, 8, 7, 9, 6, 9, 5, 8, 7, 9, 6, 9, 5, 8, 3, 1, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 1) = 401620459875167511393262495887254400 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 1 = [10, 10, 7, 5, 11, 9, 9, 9, 8, 5, 10, 5, 7, 5, 5, 0, 8, 9, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 2) = 401620459875167511393262495887254400 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 2 = [10, 10, 7, 5, 11, 9, 9, 9, 8, 5, 10, 5, 7, 5, 5, 0, 8, 9, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 3) = -39329983906942469500085094832652265600 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 3 = [10, 7, 6, 9, 7, 6, 9, 1, 3, 4, 10, 8, 11, 5, 9, 8, 5, 9, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 4) = 93698126732146872123766936848915532800 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 4 = [10, 7, 6, 5, 7, 6, 5, 1, 1, 1, 10, 8, 8, 5, 6, 3, 5, 6, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 5) = -40137578120461674102806091246397948800 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 5 = [7, 6, 6, 5, 6, 6, 5, 3, 4, 3, 2, 2, 0, 2, 2, 1, 2, 2, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root87_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 263603) 6) = -40137578120461674102806091246397948800 := by
  have bank : codeBank (Erd23Core.matrix 7 263603) 6 = [2, 6, 2, 2, 6, 2, 2, 3, 4, 1, 7, 2, 0, 6, 5, 1, 6, 5, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked87 : score (Erd23Core.matrix 7 263603) = -64433756402911080059228910317410387200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root87_0, root87_1, root87_2, root87_3, root87_4, root87_5, root87_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
