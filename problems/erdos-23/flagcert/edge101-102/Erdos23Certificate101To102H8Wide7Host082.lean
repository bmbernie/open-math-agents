import Erdos23Certificate101To102H8Wide7Data
namespace Erdos23Certificate101To102H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root82_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 0) = 8303570572696660070407808161459200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 0 = [10, 10, 8, 8, 7, 5, 5, 5, 5, 3, 7, 5, 5, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 1) = -669425595229200460510085847667200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 1 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 3, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 2) = -669425595229200460510085847667200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 2 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 3, 10, 5, 5, 5, 5, 0, 8, 8, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 3) = 8303570572696660070407808161459200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 3 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 0, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 4) = 8303570572696660070407808161459200 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 4 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 0, 10, 8, 8, 5, 5, 3, 5, 5, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 5) = 655037017433151560493370994448000 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 5 = [2, 2, 2, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root82_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 435) 6) = 655037017433151560493370994448000 := by
  have bank : codeBank (Erd23Core.matrix 7 435) 6 = [2, 2, 2, 1, 2, 2, 1, 0, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked82 : score (Erd23Core.matrix 7 435) = 24881934562497882411189994777939200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root82_0, root82_1, root82_2, root82_3, root82_4, root82_5, root82_6]
  decide +kernel

private theorem root83_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 0) = 11542863883261537851574706193945600 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 0 = [10, 10, 8, 8, 7, 5, 5, 5, 5, 4, 7, 5, 5, 5, 5, 4, 0, 0, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 1) = -4500577210449713417623064326291200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 1 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 4, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 2) = -4500577210449713417623064326291200 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 2 = [10, 10, 5, 5, 11, 8, 8, 8, 8, 4, 10, 5, 5, 5, 5, 1, 8, 8, 4, 4] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 3) = 11542863883261537851574706193945600 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 3 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 1, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 4) = 11542863883261537851574706193945600 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 4 = [10, 7, 5, 5, 7, 5, 5, 0, 0, 1, 10, 8, 8, 5, 5, 4, 5, 5, 4, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 5) = -12606058645114602433532209118121600 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 5 = [2, 2, 2, 4, 2, 2, 4, 0, 3, 3, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root83_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 1049011) 6) = -12606058645114602433532209118121600 := by
  have bank : codeBank (Erd23Core.matrix 7 1049011) 6 = [2, 2, 2, 4, 2, 2, 4, 0, 3, 3, 2, 2, 3, 2, 4, 4, 2, 4, 4, 3] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked83 : score (Erd23Core.matrix 7 1049011) = 415319938655981852413571693011200 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root83_0, root83_1, root83_2, root83_3, root83_4, root83_5, root83_6]
  decide +kernel

end Erdos23Certificate101To102H8Wide7
