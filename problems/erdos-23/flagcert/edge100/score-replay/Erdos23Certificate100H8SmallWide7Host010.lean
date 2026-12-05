import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root10_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 0) = 29726703481443751811858850261210816000 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 0 = [4, 8, 5, 3, 8, 5, 3, 9, 8, 5, 4, 1, 1, 3, 3, 0, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 1) = 29726703481443751811858850261210816000 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 1 = [4, 5, 8, 3, 5, 8, 3, 9, 5, 8, 1, 4, 1, 3, 0, 3, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 2) = -61610510772586466676668839683187584000 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 2 = [4, 2, 2, 1, 4, 3, 3, 1, 1, 0, 3, 4, 3, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 3) = -61610510772586466676668839683187584000 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 3 = [4, 2, 2, 1, 4, 3, 3, 1, 1, 0, 3, 4, 3, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 4) = -59811704497633445611838965239309158400 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 4 = [5, 5, 6, 5, 4, 3, 3, 3, 3, 3, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 5) = -59811704497633445611838965239309158400 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 5 = [5, 5, 6, 5, 1, 1, 0, 1, 0, 1, 4, 3, 3, 3, 3, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root10_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2145) 6) = 113312752972039785425925838161228595200 := by
  have bank : codeBank (Erd23Core.matrix 7 2145) 6 = [1, 1, 2, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked10 : score (Erd23Core.matrix 7 2145) = -70078270605512535527372071161343257600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root10_0, root10_1, root10_2, root10_3, root10_4, root10_5, root10_6]
  decide +kernel

private theorem root11_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 0) = 28046288071940989056927959047504464000 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 0 = [4, 8, 5, 4, 8, 5, 3, 9, 8, 5, 4, 1, 2, 3, 4, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 1) = 28046288071940989056927959047504464000 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 1 = [4, 5, 8, 4, 5, 8, 3, 9, 5, 8, 1, 4, 2, 3, 1, 4, 3, 0, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 2) = 100249671359262320827407115730984678400 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 2 = [4, 2, 2, 4, 4, 3, 8, 1, 4, 3, 3, 4, 8, 1, 3, 4, 3, 8, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 3) = -5652652741586914787142750055780070400 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 3 = [4, 2, 2, 1, 4, 3, 5, 1, 1, 0, 3, 4, 5, 1, 0, 1, 3, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 4) = -39414015689537608665483331488548361600 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 4 = [5, 5, 6, 5, 4, 3, 4, 3, 3, 3, 1, 1, 1, 1, 0, 1, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 5) = -39414015689537608665483331488548361600 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 5 = [5, 5, 6, 5, 1, 1, 1, 1, 0, 1, 4, 3, 4, 3, 3, 3, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root11_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133217) 6) = -5652652741586914787142750055780070400 := by
  have bank : codeBank (Erd23Core.matrix 7 133217) 6 = [4, 1, 2, 2, 5, 4, 3, 1, 0, 1, 5, 3, 4, 0, 1, 1, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked11 : score (Erd23Core.matrix 7 133217) = 66208910640895252036010870737336742400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root11_0, root11_1, root11_2, root11_3, root11_4, root11_5, root11_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
