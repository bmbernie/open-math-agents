import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root12_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 0) = 48845109593660068669818625677285580800 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 0 = [4, 8, 5, 3, 8, 5, 3, 9, 9, 5, 4, 1, 1, 3, 5, 0, 3, 5, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 1) = 32013768000614063260335748241832230400 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 1 = [4, 5, 8, 3, 5, 8, 3, 9, 6, 8, 1, 4, 1, 3, 1, 3, 3, 1, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 2) = -66252766371012735522984669515561308800 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 2 = [4, 2, 2, 1, 4, 3, 3, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 3) = -66252766371012735522984669515561308800 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 3 = [4, 2, 2, 1, 4, 3, 3, 1, 2, 0, 3, 4, 3, 1, 1, 1, 3, 4, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 4) = 32013768000614063260335748241832230400 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 4 = [5, 5, 6, 9, 4, 3, 8, 3, 8, 8, 1, 1, 3, 1, 3, 4, 1, 4, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 5) = -20060865848665580774126395621226371200 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 5 = [5, 5, 6, 5, 1, 1, 0, 1, 0, 2, 4, 3, 3, 3, 3, 4, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root12_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 526433) 6) = -20060865848665580774126395621226371200 := by
  have bank : codeBank (Erd23Core.matrix 7 526433) 6 = [1, 1, 6, 2, 1, 5, 0, 5, 0, 5, 1, 3, 1, 3, 1, 4, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked12 : score (Erd23Core.matrix 7 526433) = -59754618844468437403732008112625318400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root12_0, root12_1, root12_2, root12_3, root12_4, root12_5, root12_6]
  decide +kernel

private theorem root13_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 0) = 64972618827899703225871226975599824000 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 0 = [4, 8, 4, 3, 8, 3, 3, 8, 8, 3, 4, 2, 1, 4, 3, 1, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 1) = -20948100466285705519265308570320969600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 1 = [4, 5, 4, 3, 5, 3, 3, 5, 5, 3, 1, 2, 1, 1, 0, 1, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 2) = 64972618827899703225871226975599824000 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 2 = [4, 2, 4, 1, 4, 8, 3, 4, 1, 3, 3, 8, 3, 3, 0, 3, 8, 3, 8, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 3) = -20948100466285705519265308570320969600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 3 = [4, 2, 1, 1, 4, 5, 3, 1, 1, 0, 3, 5, 3, 0, 0, 0, 5, 3, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 4) = -20948100466285705519265308570320969600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 4 = [5, 5, 5, 5, 4, 4, 3, 3, 3, 3, 1, 1, 0, 0, 0, 0, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 5) = -20948100466285705519265308570320969600 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 5 = [4, 1, 2, 1, 5, 4, 3, 1, 0, 1, 5, 3, 3, 0, 0, 0, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root13_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 4193) 6) = 101947619978189968116703787807778604800 := by
  have bank : codeBank (Erd23Core.matrix 7 4193) 6 = [1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked13 : score (Erd23Core.matrix 7 4193) = 148100455768846552491385007477694374400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root13_0, root13_1, root13_2, root13_3, root13_4, root13_5, root13_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
