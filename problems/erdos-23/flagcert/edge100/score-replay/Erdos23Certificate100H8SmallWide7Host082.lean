import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root82_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 0) = 38147104117989649969111215408151756800 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 0 = [10, 10, 8, 8, 7, 5, 5, 5, 5, 3, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 1) = -16057876521874417305421290802799356800 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 1 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 3, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 2) = -16057876521874417305421290802799356800 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 2 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 3, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 3) = 38147104117989649969111215408151756800 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 3 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 0, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 4) = 38147104117989649969111215408151756800 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 4 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 0, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 5) = 19821594578163115369966913740651459200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 5 = [2, 2, 2, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 6) = 19821594578163115369966913740651459200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 6 = [2, 2, 2, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked82 : score (Erd23Core.matrix 7 435) = 121968748466546346036424892100159475200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root82_0, root82_1, root82_2, root82_3, root82_4, root82_5, root82_6]
  decide +kernel

private theorem root83_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 0) = 81929095588672585647141189757551667200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 0 = [10, 10, 8, 8, 7, 5, 5, 5, 5, 4, 7, 5, 5, 5, 5, 4, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 1) = -47265618088351672604377863769688630400 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 1 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 4, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 2) = -47265618088351672604377863769688630400 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 2 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 4, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 3) = 81929095588672585647141189757551667200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 3 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 1, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 4) = 81929095588672585647141189757551667200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 4 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 1, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 5) = -1789806090384292561861309279905916800 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 5 = [2, 2, 2, 4, 2, 2, 4, 0, 3, 3, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 6) = -1789806090384292561861309279905916800 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 6 = [2, 2, 2, 4, 2, 2, 4, 0, 3, 3, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked83 : score (Erd23Core.matrix 7 1049011) = 147676438408545826608945223173465907200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root83_0, root83_1, root83_2, root83_3, root83_4, root83_5, root83_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
