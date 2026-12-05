import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root2_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 0) = -1807562646796043399860740178713600 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 0 = [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 1) = -1807562646796043399860740178713600 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 1 = [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 2) = -1807562646796043399860740178713600 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 2 = [4, 1, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 3) = -1807562646796043399860740178713600 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 3 = [4, 1, 1, 1, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0, 0, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 4) = 814428527603431032594744069196800 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 4 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 5) = 814428527603431032594744069196800 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 5 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root2_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 33) 6) = 814428527603431032594744069196800 := by
  have bank : codeBank (Erd23Core.matrix 7 33) 6 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked2 : score (Erd23Core.matrix 7 33) = -4786965004373880501658728507264000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root2_0, root2_1, root2_2, root2_3, root2_4, root2_5, root2_6]
  decide +kernel

private theorem root3_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 0) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 0 = [4, 3, 3, 3, 3, 3, 3, 4, 3, 3, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 1) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 1 = [4, 3, 3, 3, 3, 3, 3, 4, 3, 3, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 2) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 2 = [4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 3) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 3 = [4, 1, 1, 1, 3, 3, 3, 1, 0, 0, 3, 3, 3, 1, 0, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 4) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 4 = [1, 1, 4, 1, 1, 3, 0, 3, 0, 3, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 5) = 976614081825347840311592153644800 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 5 = [1, 1, 4, 1, 1, 3, 0, 3, 0, 3, 1, 3, 0, 3, 0, 3, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root3_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 16417) 6) = 2207893370189947834767117105715200 := by
  have bank : codeBank (Erd23Core.matrix 7 16417) 6 = [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked3 : score (Erd23Core.matrix 7 16417) = 8067577861142034876636670027584000 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root3_0, root3_1, root3_2, root3_3, root3_4, root3_5, root3_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
