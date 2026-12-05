import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root54_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 0) = -26387685436929149477172350763402192000 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 0 = [9, 9, 10, 8, 6, 7, 6, 5, 3, 5, 6, 5, 4, 7, 5, 5, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 1) = -32791354709204266508915131009503859200 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 1 = [9, 6, 10, 5, 9, 11, 9, 8, 3, 8, 6, 9, 5, 6, 1, 5, 9, 7, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 2) = 49397038820149516293573080242181798400 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 2 = [6, 9, 10, 5, 9, 8, 4, 11, 8, 8, 6, 6, 2, 9, 3, 5, 9, 6, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 3) = 50251071305768263836702143906727907200 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 3 = [6, 9, 7, 9, 6, 2, 4, 3, 8, 3, 9, 6, 8, 9, 11, 9, 6, 9, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 4) = -5459107609680273116402094000495216000 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 4 = [6, 6, 2, 1, 9, 7, 5, 3, 5, 0, 9, 6, 3, 6, 7, 1, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 5) = -26387685436929149477172350763402192000 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 5 = [10, 7, 5, 5, 5, 7, 5, 1, 1, 0, 9, 9, 8, 6, 6, 3, 6, 4, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 6) = -25389586436666016461009629429318204800 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 6 = [2, 6, 1, 2, 4, 2, 2, 5, 3, 0, 5, 1, 2, 7, 6, 1, 6, 4, 2, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked54 : score (Erd23Core.matrix 7 269075) = -16767309503491074910396331817211958400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root54_0, root54_1, root54_2, root54_3, root54_4, root54_5, root54_6]
  decide +kernel

private theorem root55_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 0) = -24773211209956284135760986783314294400 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 0 = [9, 9, 10, 11, 6, 7, 10, 5, 8, 9, 6, 5, 9, 7, 9, 9, 1, 6, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 1) = -24773211209956284135760986783314294400 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 1 = [9, 6, 10, 7, 9, 11, 10, 8, 5, 9, 6, 9, 5, 6, 1, 5, 9, 7, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 2) = 20918840277986774875323581262047625600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 2 = [6, 9, 10, 7, 9, 8, 6, 11, 9, 9, 6, 6, 2, 9, 3, 5, 9, 6, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 3) = 20918840277986774875323581262047625600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 3 = [6, 9, 7, 10, 6, 2, 6, 3, 9, 5, 9, 6, 8, 9, 11, 9, 6, 9, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 4) = 41071527640122141016614142813824979200 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 4 = [6, 6, 2, 2, 9, 7, 6, 3, 6, 1, 9, 6, 3, 6, 7, 1, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 5) = 18612638799737834699070701056042464000 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 5 = [10, 7, 5, 6, 5, 7, 6, 1, 2, 1, 9, 9, 8, 6, 6, 3, 6, 4, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 6) = 18612638799737834699070701056042464000 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 6 = [7, 10, 5, 6, 9, 6, 6, 9, 8, 3, 5, 1, 2, 7, 6, 1, 6, 4, 2, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked55 : score (Erd23Core.matrix 7 301843) = 70588063375658791893880733883376569600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root55_0, root55_1, root55_2, root55_3, root55_4, root55_5, root55_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
