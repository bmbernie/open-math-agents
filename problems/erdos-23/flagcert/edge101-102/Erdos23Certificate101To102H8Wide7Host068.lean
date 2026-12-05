import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root68_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 0) = 8350064945076005115982570835251200 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 9, 9, 9, 9, 5, 11, 9, 9, 8, 5, 5, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 1) = 1749786618715692044293530042595200 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 6, 5, 5, 5, 0, 1, 1, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 2) = 1749786618715692044293530042595200 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 6, 5, 5, 5, 0, 1, 1, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 3) = -564241094034666522664555269273600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 2, 2, 8, 8, 8, 3, 4, 4, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 4) = 1749786618715692044293530042595200 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 4 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 10, 2, 0, 3, 1, 4, 5, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 5) = 1749786618715692044293530042595200 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 5 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 10, 2, 0, 3, 1, 4, 5, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 6) = -564241094034666522664555269273600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 6 = [2, 2, 6, 6, 2, 6, 6, 5, 5, 10, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked68 : score (Erd23Core.matrix 7 1574003) = 14220729231869440247827580467084800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root68_0, root68_1, root68_2, root68_3, root68_4, root68_5, root68_6]
  decide +kernel

private theorem root69_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 0) = -4360239543336974536971362426611200 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 0 = [10, 11, 9, 8, 9, 7, 5, 9, 8, 5, 9, 5, 5, 8, 8, 3, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 1) = -4360239543336974536971362426611200 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 1 = [10, 7, 9, 5, 9, 11, 8, 9, 5, 8, 5, 9, 5, 3, 0, 3, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 2) = 462379103554470317816123139724800 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 2 = [10, 7, 6, 5, 9, 8, 8, 5, 5, 3, 5, 6, 5, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 3) = 462379103554470317816123139724800 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 3 = [10, 6, 7, 5, 6, 5, 5, 1, 1, 0, 8, 9, 8, 5, 3, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 4) = -17416473512802135087824287718400 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 4 = [7, 6, 6, 5, 6, 5, 5, 3, 3, 3, 2, 1, 0, 2, 1, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 5) = -17416473512802135087824287718400 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 5 = [6, 7, 6, 5, 2, 2, 1, 1, 0, 1, 6, 3, 3, 5, 5, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 6) = 1686535963571827921315130055072000 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 6 = [2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 2, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked69 : score (Erd23Core.matrix 7 2163) = -6144017863018784787170997094137600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root69_0, root69_1, root69_2, root69_3, root69_4, root69_5, root69_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
