import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root68_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 0) = 174324393754920337484648024785480320000 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 0 = [10, 11, 11, 8, 9, 9, 5, 11, 9, 9, 9, 9, 5, 11, 9, 9, 8, 5, 5, 10] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 1) = -17620952238243975006265161313488441600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 1 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 6, 5, 5, 5, 0, 1, 1, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 2) = -17620952238243975006265161313488441600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 2 = [10, 7, 7, 5, 9, 9, 8, 7, 6, 6, 5, 5, 5, 0, 1, 1, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 3) = -71137274478588606836465179147732492800 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 3 = [10, 6, 6, 5, 6, 6, 5, 2, 2, 2, 8, 8, 8, 3, 4, 4, 3, 4, 4, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 4) = -17620952238243975006265161313488441600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 4 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 10, 2, 0, 3, 1, 4, 5, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 5) = -17620952238243975006265161313488441600 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 5 = [7, 6, 7, 9, 6, 7, 9, 5, 8, 10, 2, 0, 3, 1, 4, 5, 1, 4, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root68_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1574003) 6) = -71137274478588606836465179147732492800 := by
  have bank : codeBank (Erd23Core.matrix 7 1574003) 6 = [2, 2, 6, 6, 2, 6, 6, 5, 5, 10, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked68 : score (Erd23Core.matrix 7 1574003) = -38433964155232776213342978763938432000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root68_0, root68_1, root68_2, root68_3, root68_4, root68_5, root68_6]
  decide +kernel

private theorem root69_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 0) = -46514298843062233018062879953360505600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 0 = [10, 11, 9, 8, 9, 7, 5, 9, 8, 5, 9, 5, 5, 8, 8, 3, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 1) = -46514298843062233018062879953360505600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 1 = [10, 7, 9, 5, 9, 11, 8, 9, 5, 8, 5, 9, 5, 3, 0, 3, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 2) = -9747194060469007780421371764801609600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 2 = [10, 7, 6, 5, 9, 8, 8, 5, 5, 3, 5, 6, 5, 1, 0, 1, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 3) = -9747194060469007780421371764801609600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 3 = [10, 6, 7, 5, 6, 5, 5, 1, 1, 0, 8, 9, 8, 5, 3, 5, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 4) = -20669705017482825834698782114790889600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 4 = [7, 6, 6, 5, 6, 5, 5, 3, 3, 3, 2, 1, 0, 2, 1, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 5) = -20669705017482825834698782114790889600 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 5 = [6, 7, 6, 5, 2, 2, 1, 1, 0, 1, 6, 3, 3, 5, 5, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root69_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 2163) 6) = 64267674059480995916071977737527200000 := by
  have bank : codeBank (Erd23Core.matrix 7 2163) 6 = [2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 2, 0, 1, 1, 2, 1, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked69 : score (Erd23Core.matrix 7 2163) = -89594721782547137350294089928378809600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root69_0, root69_1, root69_2, root69_3, root69_4, root69_5, root69_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
