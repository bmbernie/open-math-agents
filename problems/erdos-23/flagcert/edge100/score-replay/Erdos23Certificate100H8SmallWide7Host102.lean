import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root102_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 0) = -13878135886022608355621575240957056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 0 = [10, 10, 11, 8, 7, 10, 5, 9, 6, 9, 7, 10, 5, 9, 6, 9, 5, 1, 7, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 1) = -13878135886022608355621575240957056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 1 = [10, 10, 7, 5, 11, 10, 8, 9, 9, 6, 10, 7, 5, 5, 7, 1, 9, 9, 6, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 2) = -13878135886022608355621575240957056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 2 = [10, 10, 7, 5, 11, 10, 8, 9, 9, 6, 10, 7, 5, 5, 7, 1, 9, 9, 6, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 3) = -13878135886022608355621575240957056000 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 3 = [10, 7, 10, 5, 7, 10, 5, 5, 1, 7, 10, 11, 8, 9, 6, 9, 9, 6, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 4) = -3359827262227606377626962232611891200 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 4 = [10, 7, 6, 9, 7, 6, 9, 2, 3, 6, 10, 8, 11, 6, 9, 9, 6, 9, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 5) = -3359827262227606377626962232611891200 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 5 = [7, 10, 6, 9, 10, 6, 9, 8, 11, 9, 7, 2, 3, 6, 9, 6, 6, 9, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root102_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1582515) 6) = 127479142249768991664448403953919904000 := by
  have bank : codeBank (Erd23Core.matrix 7 1582515) 6 = [2, 2, 6, 6, 2, 6, 6, 3, 7, 9, 2, 7, 3, 6, 6, 9, 6, 6, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked102 : score (Erd23Core.matrix 7 1582515) = 65246944181223345486708178524867897600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root102_0, root102_1, root102_2, root102_3, root102_4, root102_5, root102_6]
  decide +kernel

private theorem root103_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 0) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 0 = [10, 10, 11, 8, 7, 10, 5, 10, 5, 8, 7, 10, 5, 10, 5, 8, 7, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 1) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 1 = [10, 10, 7, 5, 11, 10, 8, 10, 8, 5, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 2) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 2 = [10, 10, 7, 5, 11, 10, 8, 10, 8, 5, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 3) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 3 = [10, 7, 10, 5, 7, 10, 5, 7, 0, 5, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 4) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 4 = [10, 7, 10, 5, 7, 10, 5, 7, 0, 5, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 5) = 20304048889281817875461977053941587200 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 5 = [7, 10, 10, 5, 10, 10, 5, 11, 8, 8, 7, 7, 0, 10, 5, 5, 10, 5, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root103_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 26035) 6) = 18206197491245472130634360390216620800 := by
  have bank : codeBank (Erd23Core.matrix 7 26035) 6 = [2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked103 : score (Erd23Core.matrix 7 26035) = 140030490826936379383406222713866144000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root103_0, root103_1, root103_2, root103_3, root103_4, root103_5, root103_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
