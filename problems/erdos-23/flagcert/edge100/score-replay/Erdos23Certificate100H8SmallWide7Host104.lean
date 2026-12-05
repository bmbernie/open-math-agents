import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root104_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 0) = -129248631796745904371747306996239670400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 0 = [10, 10, 11, 11, 7, 10, 9, 10, 9, 11, 7, 10, 9, 10, 9, 11, 7, 3, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 1) = 10877809891138211653052467570479648000 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 1 = [10, 10, 7, 7, 11, 10, 9, 10, 9, 7, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 2) = 10877809891138211653052467570479648000 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 2 = [10, 10, 7, 7, 11, 10, 9, 10, 9, 7, 10, 7, 5, 7, 5, 0, 10, 8, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 3) = 9179405271994118392802386060181798400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 3 = [10, 7, 10, 6, 7, 10, 6, 7, 1, 6, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 4) = 9179405271994118392802386060181798400 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 4 = [10, 7, 10, 6, 7, 10, 6, 7, 1, 6, 10, 11, 8, 10, 5, 8, 10, 5, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 5) = 10877809891138211653052467570479648000 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 5 = [7, 10, 10, 7, 10, 10, 7, 11, 9, 9, 7, 7, 0, 10, 5, 5, 10, 5, 5, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root104_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 58803) 6) = -9975183925840623805804922861601465600 := by
  have bank : codeBank (Erd23Core.matrix 7 58803) 6 = [7, 6, 6, 7, 6, 6, 7, 3, 6, 6, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked104 : score (Erd23Core.matrix 7 58803) = -88231575505183656432790055026038595200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root104_0, root104_1, root104_2, root104_3, root104_4, root104_5, root104_6]
  decide +kernel

private theorem root105_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 0) = -7053119662413993352979224121871379200 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 0 = [10, 10, 11, 10, 7, 10, 7, 10, 7, 9, 7, 10, 7, 10, 7, 9, 7, 0, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 1) = -4843212016702230179981125800765148800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 1 = [10, 10, 7, 10, 11, 10, 11, 10, 11, 9, 10, 7, 10, 7, 10, 5, 10, 11, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 2) = -4843212016702230179981125800765148800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 2 = [10, 10, 7, 10, 11, 10, 11, 10, 11, 9, 10, 7, 10, 7, 10, 5, 10, 11, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 3) = -7053119662413993352979224121871379200 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 3 = [10, 7, 10, 7, 7, 10, 7, 7, 0, 5, 10, 11, 10, 10, 7, 9, 10, 7, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 4) = -7053119662413993352979224121871379200 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 4 = [10, 7, 10, 7, 7, 10, 7, 7, 0, 5, 10, 11, 10, 10, 7, 9, 10, 7, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 5) = -15013450336704521924408771557297987200 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 5 = [7, 10, 10, 6, 10, 10, 6, 11, 8, 8, 7, 7, 2, 10, 6, 6, 10, 6, 6, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root105_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 222643) 6) = -36196538430206414920393478581924348800 := by
  have bank : codeBank (Erd23Core.matrix 7 222643) 6 = [10, 7, 7, 6, 7, 7, 6, 0, 2, 2, 10, 10, 8, 7, 6, 6, 7, 6, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked105 : score (Erd23Core.matrix 7 222643) = -82055771787557377263702174106366771200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root105_0, root105_1, root105_2, root105_3, root105_4, root105_5, root105_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
