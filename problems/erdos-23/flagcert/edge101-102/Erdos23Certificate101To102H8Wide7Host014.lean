import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root14_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 0) = 10508076388689762014293677644620800 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 0 = [8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 1) = -5209045459738961045538639216556800 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 1 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 2) = -5209045459738961045538639216556800 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 2 = [5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 3) = 23863754583468902785154004086400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 3 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 4) = 23863754583468902785154004086400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 4 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 5) = 23863754583468902785154004086400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 5 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root14_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 3) 6) = 23863754583468902785154004086400 := by
  have bank : codeBank (Erd23Core.matrix 7 3) 6 = [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked14 : score (Erd23Core.matrix 7 3) = 185440487545715534357015227852800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root14_0, root14_1, root14_2, root14_3, root14_4, root14_5, root14_6]
  decide +kernel

private theorem root15_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 0) = -4517214738316878750346521103392000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 0 = [11, 8, 8, 8, 8, 8, 8, 3, 3, 3, 8, 8, 8, 3, 3, 3, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 1) = -3651941243849297268575249115264000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 1 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 2) = -3651941243849297268575249115264000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 2 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 3) = -3651941243849297268575249115264000 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 3 = [7, 5, 5, 5, 5, 5, 5, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 4) = -543273321348074673007719765667200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 4 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 5) = -543273321348074673007719765667200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 5 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root15_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 11) 6) = -543273321348074673007719765667200 := by
  have bank : codeBank (Erd23Core.matrix 7 11) 6 = [2, 2, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked15 : score (Erd23Core.matrix 7 11) = -17102858433908994575095427746185600 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root15_0, root15_1, root15_2, root15_3, root15_4, root15_5, root15_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
