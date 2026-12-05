import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root40_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 0) = -108090883405903185160710274979395200 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 0 = [9, 9, 8, 10, 5, 6, 7, 4, 5, 5, 5, 4, 5, 6, 7, 5, 2, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 1) = 66036978889451269292660491639353600 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 1 = [9, 6, 5, 10, 8, 9, 11, 4, 8, 8, 4, 5, 9, 2, 6, 5, 6, 8, 9, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 2) = 66036978889451269292660491639353600 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 2 = [6, 9, 5, 10, 8, 4, 8, 9, 11, 8, 4, 2, 6, 5, 9, 5, 6, 8, 4, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 3) = -106372880275203043880139833449593600 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 3 = [6, 5, 9, 7, 2, 4, 2, 5, 0, 3, 4, 8, 6, 9, 5, 9, 6, 2, 4, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 4) = -106372880275203043880139833449593600 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 4 = [6, 2, 4, 2, 5, 9, 7, 5, 0, 3, 4, 8, 6, 6, 2, 4, 9, 5, 9, 5] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 5) = 313334692993095856555798393167052800 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 5 = [2, 6, 4, 2, 4, 6, 2, 8, 3, 3, 5, 5, 2, 9, 6, 4, 9, 4, 6, 8] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root40_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 221459) 6) = -108090883405903185160710274979395200 := by
  have bank : codeBank (Erd23Core.matrix 7 221459) 6 = [10, 7, 5, 5, 5, 7, 5, 0, 1, 1, 9, 9, 8, 5, 6, 4, 5, 4, 6, 2] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked40 : score (Erd23Core.matrix 7 221459) = 16481123409785937059419159587782400 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root40_0, root40_1, root40_2, root40_3, root40_4, root40_5, root40_6]
  decide +kernel

private theorem root41_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 0) = -83838962836314556959804189945609600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 0 = [9, 9, 8, 9, 5, 6, 6, 4, 3, 3, 5, 4, 6, 6, 7, 5, 2, 1, 2, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 1) = -83838962836314556959804189945609600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 1 = [9, 6, 5, 6, 8, 9, 9, 4, 3, 3, 4, 5, 6, 2, 2, 1, 6, 5, 7, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 2) = -296744584581461771229360627864460800 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 2 = [6, 9, 5, 9, 8, 4, 9, 9, 11, 8, 4, 2, 6, 5, 8, 3, 6, 9, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 3) = -296744584581461771229360627864460800 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 3 = [6, 5, 9, 9, 2, 4, 6, 5, 3, 8, 4, 8, 9, 9, 8, 11, 6, 6, 9, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 4) = -83838962836314556959804189945609600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 4 = [6, 2, 4, 1, 5, 9, 7, 5, 1, 3, 4, 8, 5, 6, 2, 3, 9, 6, 9, 6] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 5) = -83838962836314556959804189945609600 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 5 = [2, 6, 4, 1, 4, 6, 2, 8, 5, 3, 5, 5, 1, 9, 7, 3, 9, 6, 6, 9] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root41_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 418067) 6) = -23215393340545678379606810624544000 := by
  have bank : codeBank (Erd23Core.matrix 7 418067) 6 = [6, 6, 1, 1, 9, 7, 5, 3, 5, 1, 9, 5, 3, 5, 7, 1, 9, 9, 6, 6] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked41 : score (Erd23Core.matrix 7 418067) = -952060413848727448677544826135904000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root41_0, root41_1, root41_2, root41_3, root41_4, root41_5, root41_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
