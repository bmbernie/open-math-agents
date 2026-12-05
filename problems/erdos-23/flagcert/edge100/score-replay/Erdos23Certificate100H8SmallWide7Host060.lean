import Erdos23Certificate100H8SmallWide7Data
namespace Erdos23Certificate100H8SmallWide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root60_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 0) = -7548554278987429479418851029074972800 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 0 = [10, 8, 8, 11, 5, 5, 9, 4, 8, 8, 5, 5, 9, 4, 8, 8, 1, 3, 3, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 1) = 26359927224999839648733846208394044800 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 1 = [10, 5, 5, 7, 8, 8, 9, 4, 5, 5, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 2) = 26359927224999839648733846208394044800 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 2 = [10, 5, 5, 7, 8, 8, 9, 4, 5, 5, 5, 5, 5, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 3) = -39998297144677469176330508872684800000 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 3 = [10, 5, 5, 6, 5, 5, 6, 1, 1, 1, 8, 8, 8, 4, 3, 3, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 4) = -28972116578929235235242744701882483200 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 4 = [2, 2, 4, 2, 2, 4, 2, 3, 1, 4, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 5) = -28972116578929235235242744701882483200 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 5 = [2, 2, 4, 2, 2, 4, 2, 3, 1, 4, 2, 3, 0, 4, 1, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root60_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 49203) 6) = 2401256482320233414951471607522681600 := by
  have bank : codeBank (Erd23Core.matrix 7 49203) 6 = [7, 6, 5, 5, 6, 5, 5, 3, 3, 4, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked60 : score (Erd23Core.matrix 7 49203) = -50369973649203456413815685281213968000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root60_0, root60_1, root60_2, root60_3, root60_4, root60_5, root60_6]
  decide +kernel

private theorem root61_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 0) = -8452561123811583384067428407035056000 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 0 = [10, 8, 8, 8, 5, 5, 5, 4, 4, 3, 5, 5, 5, 4, 4, 3, 1, 1, 0, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 1) = -8452561123811583384067428407035056000 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 1 = [10, 5, 5, 5, 8, 8, 8, 4, 4, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 2) = -8452561123811583384067428407035056000 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 2 = [10, 5, 5, 5, 8, 8, 8, 4, 4, 3, 5, 5, 5, 1, 1, 0, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 3) = -8452561123811583384067428407035056000 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 3 = [10, 5, 5, 5, 5, 5, 5, 1, 1, 0, 8, 8, 8, 4, 4, 3, 4, 4, 3, 2] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 4) = 139520274365392102070940560679239731200 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 4 = [2, 2, 4, 4, 2, 4, 4, 3, 3, 8, 2, 3, 3, 4, 4, 8, 4, 4, 8, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 5) = -17459177717028074502532390455134073600 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 5 = [2, 2, 4, 1, 2, 4, 1, 3, 0, 5, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root61_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 540723) 6) = -17459177717028074502532390455134073600 := by
  have bank : codeBank (Erd23Core.matrix 7 540723) 6 = [2, 2, 4, 1, 2, 4, 1, 3, 0, 5, 2, 3, 0, 4, 1, 5, 4, 1, 5, 5] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked61 : score (Erd23Core.matrix 7 540723) = 70791674436089619529606066140831360000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root61_0, root61_1, root61_2, root61_3, root61_4, root61_5, root61_6]
  decide +kernel

end Erdos23Certificate100H8SmallWide7
