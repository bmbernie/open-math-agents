import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root54_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 0) = 69499619974796169104077145474275200 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 0 = [9, 9, 10, 8, 6, 7, 6, 5, 3, 5, 6, 5, 4, 7, 5, 5, 1, 2, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 1) = -316700689826429304522926676910387200 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 1 = [9, 6, 10, 5, 9, 11, 9, 8, 3, 8, 6, 9, 5, 6, 1, 5, 9, 7, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 2) = 390562874625710929280452197157612800 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 2 = [6, 9, 10, 5, 9, 8, 4, 11, 8, 8, 6, 6, 2, 9, 3, 5, 9, 6, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 3) = 329502284982089800367907196601078400 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 3 = [6, 9, 7, 9, 6, 2, 4, 3, 8, 3, 9, 6, 8, 9, 11, 9, 6, 9, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 4) = 60767471423442858505130261032732800 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 4 = [6, 6, 2, 1, 9, 7, 5, 3, 5, 0, 9, 6, 3, 6, 7, 1, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 5) = 69499619974796169104077145474275200 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 5 = [10, 7, 5, 5, 5, 7, 5, 1, 1, 0, 9, 9, 8, 6, 6, 3, 6, 4, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root54_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 269075) 6) = -61077858059019135798455743650729600 := by
  have bank : codeBank (Erd23Core.matrix 7 269075) 6 = [2, 6, 1, 2, 4, 2, 2, 5, 3, 0, 5, 1, 2, 7, 6, 1, 6, 4, 2, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked54 : score (Erd23Core.matrix 7 269075) = 542053323095387486040261525178857600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root54_0, root54_1, root54_2, root54_3, root54_4, root54_5, root54_6]
  decide +kernel

private theorem root55_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 0) = -104586074810926768765135364038473600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 0 = [9, 9, 10, 11, 6, 7, 10, 5, 8, 9, 6, 5, 9, 7, 9, 9, 1, 6, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 1) = -104586074810926768765135364038473600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 1 = [9, 6, 10, 7, 9, 11, 10, 8, 5, 9, 6, 9, 5, 6, 1, 5, 9, 7, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 2) = 220382781053074110631544331372163200 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 2 = [6, 9, 10, 7, 9, 8, 6, 11, 9, 9, 6, 6, 2, 9, 3, 5, 9, 6, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 3) = 220382781053074110631544331372163200 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 3 = [6, 9, 7, 10, 6, 2, 6, 3, 9, 5, 9, 6, 8, 9, 11, 9, 6, 9, 4, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 4) = -1951194404925823768965877662547200 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 4 = [6, 6, 2, 2, 9, 7, 6, 3, 6, 1, 9, 6, 3, 6, 7, 1, 9, 9, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 5) = 12943428209884485612739992461817600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 5 = [10, 7, 5, 6, 5, 7, 6, 1, 2, 1, 9, 9, 8, 6, 6, 3, 6, 4, 5, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root55_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301843) 6) = 12943428209884485612739992461817600 := by
  have bank : codeBank (Erd23Core.matrix 7 301843) 6 = [7, 10, 5, 6, 9, 6, 6, 9, 8, 3, 5, 1, 2, 7, 6, 1, 6, 4, 2, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked55 : score (Erd23Core.matrix 7 301843) = 255529074499137831189332041928467200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root55_0, root55_1, root55_2, root55_3, root55_4, root55_5, root55_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
