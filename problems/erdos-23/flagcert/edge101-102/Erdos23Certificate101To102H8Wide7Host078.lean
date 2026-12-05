import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root78_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 0) = 4167587525092515415802760070636800 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 0 = [10, 11, 9, 11, 9, 7, 9, 10, 11, 9, 9, 5, 9, 9, 11, 8, 5, 8, 3, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 1) = -2530240657999810474146751820851200 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 1 = [10, 7, 9, 7, 9, 11, 9, 10, 7, 9, 5, 9, 5, 5, 0, 3, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 2) = 1828443524388765225563958905923200 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 2 = [10, 7, 6, 7, 9, 8, 9, 6, 7, 5, 5, 6, 5, 2, 0, 1, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 3) = 472032344550075406612987832236800 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 3 = [10, 6, 7, 6, 6, 5, 6, 2, 2, 1, 8, 9, 8, 6, 3, 5, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 4) = 1828443524388765225563958905923200 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 4 = [7, 6, 10, 7, 6, 9, 7, 8, 5, 9, 2, 5, 0, 6, 1, 5, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 5) = 472032344550075406612987832236800 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 5 = [6, 7, 10, 6, 2, 6, 2, 5, 1, 6, 6, 8, 3, 9, 5, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root78_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 51315) 6) = -1551201729667350565939793200080000 := by
  have bank : codeBank (Erd23Core.matrix 7 51315) 6 = [7, 6, 7, 6, 6, 7, 5, 5, 3, 6, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked78 : score (Erd23Core.matrix 7 51315) = 4687096875303035640070108526025600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root78_0, root78_1, root78_2, root78_3, root78_4, root78_5, root78_6]
  decide +kernel

private theorem root79_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 0) = -3882659497006285438632750602764800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 0 = [10, 11, 9, 9, 9, 7, 5, 10, 8, 5, 9, 5, 7, 9, 9, 5, 5, 3, 0, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 1) = -2135768593034483866848745225900800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 1 = [10, 7, 9, 6, 9, 11, 8, 10, 5, 8, 5, 9, 6, 5, 1, 4, 9, 3, 8, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 2) = 518746236196930748231407213046400 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 2 = [10, 7, 6, 9, 9, 8, 11, 6, 9, 8, 5, 6, 9, 2, 3, 4, 4, 8, 8, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 3) = -3198680050967413003735461653443200 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 3 = [10, 6, 7, 5, 6, 5, 7, 2, 1, 0, 8, 9, 9, 6, 3, 5, 4, 5, 5, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 4) = 41991766081467481739638917446400 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 4 = [7, 6, 10, 5, 6, 9, 6, 8, 3, 8, 2, 5, 1, 6, 1, 5, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 5) = -2684335726821273507335126018044800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 5 = [6, 7, 10, 5, 2, 6, 2, 5, 0, 5, 6, 8, 4, 9, 5, 8, 4, 2, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root79_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 149619) 6) = -1774492800125358370668002436844800 := by
  have bank : codeBank (Erd23Core.matrix 7 149619) 6 = [6, 2, 2, 2, 7, 6, 5, 1, 0, 2, 6, 3, 4, 1, 2, 2, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked79 : score (Erd23Core.matrix 7 149619) = -13115198665676415957249039806505600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root79_0, root79_1, root79_2, root79_3, root79_4, root79_5, root79_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
