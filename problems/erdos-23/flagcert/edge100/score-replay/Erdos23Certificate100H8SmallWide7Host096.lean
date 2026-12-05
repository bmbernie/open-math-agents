import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root96_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 0) = 48414812867269586410492048664431180800 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 0 = [10, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 1) = 58965748590084710943513561589615104000 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 1 = [10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 2) = 58965748590084710943513561589615104000 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 2 = [10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 3) = 48414812867269586410492048664431180800 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 3 = [10, 7, 7, 7, 7, 7, 7, 0, 0, 0, 10, 10, 10, 7, 7, 7, 7, 7, 7, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 4) = 48414812867269586410492048664431180800 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 4 = [10, 7, 7, 7, 7, 7, 7, 0, 0, 0, 10, 10, 10, 7, 7, 7, 7, 7, 7, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 5) = 48414812867269586410492048664431180800 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 5 = [10, 7, 7, 7, 7, 7, 7, 0, 0, 0, 10, 10, 10, 7, 7, 7, 7, 7, 7, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root96_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 203187) 6) = 48414812867269586410492048664431180800 := by
  have bank : codeBank (Erd23Core.matrix 7 203187) 6 = [10, 7, 7, 7, 7, 7, 7, 0, 0, 0, 10, 10, 10, 7, 7, 7, 7, 7, 7, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked96 : score (Erd23Core.matrix 7 203187) = 360005561516517353939487366501386112000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root96_0, root96_1, root96_2, root96_3, root96_4, root96_5, root96_6]
  decide +kernel

private theorem root97_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 0) = 22706875647437833584918478545944630400 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 0 = [10, 10, 10, 11, 7, 7, 10, 7, 9, 9, 7, 7, 10, 7, 9, 9, 0, 5, 5, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 1) = -41098865175674346913536168847635955200 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 1 = [10, 10, 10, 7, 11, 11, 10, 11, 9, 9, 10, 10, 7, 10, 5, 5, 11, 9, 9, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 2) = -41098865175674346913536168847635955200 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 2 = [10, 10, 10, 7, 11, 11, 10, 11, 9, 9, 10, 10, 7, 10, 5, 5, 11, 9, 9, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 3) = 22706875647437833584918478545944630400 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 3 = [10, 7, 7, 10, 7, 7, 10, 0, 5, 5, 10, 10, 11, 7, 9, 9, 7, 9, 9, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 4) = -19748720274567619064138749579410864000 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 4 = [10, 7, 7, 6, 7, 7, 6, 0, 2, 1, 10, 10, 8, 7, 6, 5, 7, 6, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 5) = -19748720274567619064138749579410864000 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 5 = [10, 7, 7, 6, 7, 7, 6, 0, 2, 1, 10, 10, 8, 7, 6, 5, 7, 6, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root97_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 301491) 6) = 107474397313702752399251465777487513600 := by
  have bank : codeBank (Erd23Core.matrix 7 301491) 6 = [7, 10, 6, 6, 10, 6, 6, 8, 8, 3, 7, 2, 2, 6, 6, 2, 6, 6, 2, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked97 : score (Erd23Core.matrix 7 301491) = 31192977708094487613738586015283136000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root97_0, root97_1, root97_2, root97_3, root97_4, root97_5, root97_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
