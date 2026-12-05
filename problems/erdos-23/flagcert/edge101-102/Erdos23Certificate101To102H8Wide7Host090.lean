import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root90_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 0) = -1266733600675986272474453440262400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 0 = [10, 10, 9, 9, 7, 7, 7, 7, 7, 7, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 1) = -6674592204501779383843237045056000 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 1 = [10, 10, 9, 9, 11, 11, 11, 11, 11, 11, 10, 9, 9, 9, 9, 8, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 2) = 4329061123685600185409121018192000 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 2 = [10, 10, 6, 6, 11, 8, 8, 8, 8, 3, 10, 6, 6, 6, 6, 2, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 3) = -1266733600675986272474453440262400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 3 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 4) = -1266733600675986272474453440262400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 4 = [10, 7, 7, 7, 7, 5, 5, 0, 0, 0, 10, 9, 9, 7, 7, 7, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 5) = -1259354301912024206372644515062400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 5 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root90_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 68019) 6) = -1259354301912024206372644515062400 := by
  have bank : codeBank (Erd23Core.matrix 7 68019) 6 = [6, 7, 7, 7, 2, 2, 1, 0, 0, 0, 6, 6, 5, 7, 7, 7, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked90 : score (Erd23Core.matrix 7 68019) = -8664440486668186428602765377776000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root90_0, root90_1, root90_2, root90_3, root90_4, root90_5, root90_6]
  decide +kernel

private theorem root91_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 0) = 3863872035002852816482139876352000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 0 = [10, 10, 9, 9, 7, 7, 5, 7, 5, 5, 7, 5, 7, 5, 7, 5, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 1) = 618836862226211138941566241075200 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 1 = [10, 10, 9, 6, 11, 11, 8, 11, 8, 8, 10, 9, 6, 9, 6, 4, 11, 8, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 2) = 618836862226211138941566241075200 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 2 = [10, 10, 6, 9, 11, 8, 11, 8, 11, 8, 10, 6, 9, 6, 9, 4, 8, 11, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 3) = 3863872035002852816482139876352000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 3 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 4) = 3863872035002852816482139876352000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 4 = [10, 7, 7, 5, 7, 5, 7, 0, 0, 0, 10, 9, 9, 7, 5, 5, 5, 7, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 5) = 876126494286458498622349087200000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 5 = [6, 7, 7, 5, 2, 2, 2, 0, 0, 0, 6, 6, 4, 7, 5, 5, 2, 2, 2, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root91_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 133555) 6) = 876126494286458498622349087200000 := by
  have bank : codeBank (Erd23Core.matrix 7 133555) 6 = [6, 2, 2, 2, 7, 7, 5, 0, 0, 0, 6, 6, 4, 2, 2, 2, 7, 5, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked91 : score (Erd23Core.matrix 7 133555) = 14581542818033897724574250285606400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root91_0, root91_1, root91_2, root91_3, root91_4, root91_5, root91_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
