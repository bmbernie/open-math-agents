import Erdos23Certificate90H8Wide7Data
namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem root34_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 0) = 108836254888744393045541993087462400 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 0 = [9, 9, 8, 8, 5, 5, 5, 3, 3, 3, 5, 3, 3, 5, 5, 3, 0, 0, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 1) = 152004172844790753588812608522732800 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 1 = [9, 6, 5, 5, 8, 8, 8, 3, 3, 3, 4, 3, 3, 1, 1, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 2) = 152004172844790753588812608522732800 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 2 = [6, 9, 5, 5, 8, 3, 3, 8, 8, 3, 4, 1, 1, 3, 3, 0, 3, 3, 0, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 3) = -19377477103047660672100843180809600 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 3 = [6, 5, 5, 5, 2, 1, 1, 0, 0, 0, 4, 3, 3, 3, 3, 3, 1, 1, 0, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 4) = -19377477103047660672100843180809600 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 4 = [6, 2, 1, 1, 5, 5, 5, 0, 0, 0, 4, 3, 3, 1, 1, 0, 3, 3, 3, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 5) = 8503715675043376865688850647408000 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 5 = [2, 2, 1, 1, 1, 2, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root34_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 275) 6) = 8503715675043376865688850647408000 := by
  have bank : codeBank (Erd23Core.matrix 7 275) 6 = [2, 2, 1, 1, 1, 2, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked34 : score (Erd23Core.matrix 7 275) = 391097077722317332610343225066124800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root34_0, root34_1, root34_2, root34_3, root34_4, root34_5, root34_6]
  decide +kernel

private theorem root35_0 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 0) = 22772722428314871652302769317657600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 0 = [9, 9, 8, 8, 5, 6, 5, 3, 3, 3, 5, 4, 3, 5, 5, 3, 1, 0, 1, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_1 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 1) = 22772722428314871652302769317657600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 1 = [9, 6, 5, 5, 8, 9, 8, 3, 3, 3, 4, 5, 3, 1, 1, 0, 5, 3, 5, 0] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_2 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 2) = -74310981102639557238534056811849600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 2 = [6, 9, 5, 5, 8, 4, 3, 8, 8, 3, 4, 2, 1, 3, 3, 0, 4, 3, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_3 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 3) = -74310981102639557238534056811849600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 3 = [6, 5, 9, 5, 2, 4, 1, 3, 0, 3, 4, 8, 3, 8, 3, 8, 4, 1, 3, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_4 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 4) = 8487730617511775406484373034969600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 4 = [6, 2, 1, 1, 5, 5, 5, 1, 0, 0, 4, 3, 3, 2, 1, 0, 4, 3, 3, 1] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_5 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 5) = 8487730617511775406484373034969600 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 5 = [2, 6, 1, 1, 4, 2, 1, 3, 3, 0, 5, 1, 0, 5, 5, 0, 4, 3, 1, 3] := by decide +kernel
  rw [bank]
  decide +kernel

private theorem root35_6 :
    rootPrepared (codeBank (Erd23Core.matrix 7 8467) 6) = 80137478710561678234550024532768000 := by
  have bank : codeBank (Erd23Core.matrix 7 8467) 6 = [2, 2, 1, 1, 1, 2, 1, 0, 1, 0, 1, 1, 0, 1, 2, 0, 1, 1, 1, 1] := by decide +kernel
  rw [bank]
  decide +kernel

theorem checked35 : score (Erd23Core.matrix 7 8467) = -5963577403064142124943804385676800 := by
  unfold score
  change (([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).map _).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    root35_0, root35_1, root35_2, root35_3, root35_4, root35_5, root35_6]
  decide +kernel

end Erdos23Certificate90H8Wide7
