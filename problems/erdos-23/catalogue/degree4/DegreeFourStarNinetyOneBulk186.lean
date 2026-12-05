import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B372 : AdjMatrix 9 := paddedMatrix 9 217579396454252353651230
private def tag372 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 2, 6, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad372 : checkPaddedMatrix 9 12427804747 217579396454252353651230 = true := by decide +kernel
private theorem tagOK372 : checkTags B372 models tag372 = true := by decide +kernel
private theorem deg372 : degree B372 0 = 4 := by decide +kernel
private theorem score372 : evalTaggedGroups groups B372 tag372 = -336859752579786458370288 := by decide +kernel

theorem checked372 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 372))) < 0 := by
  change evalPreparedRows rows (matrix 9 12427804747) < 0
  have eq : B372 = matrix 9 12427804747 := paddedMatrix_eq pad372
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B372 tag372 deg372 modelsChecked tagOK372, score372]
  decide +kernel

private def B373 : AdjMatrix 9 := paddedMatrix 9 217579684689026551874078
private def tag373 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 1, 5, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad373 : checkPaddedMatrix 9 12428329035 217579684689026551874078 = true := by decide +kernel
private theorem tagOK373 : checkTags B373 models tag373 = true := by decide +kernel
private theorem deg373 : degree B373 0 = 4 := by decide +kernel
private theorem score373 : evalTaggedGroups groups B373 tag373 = -17481723431302679825541456 := by decide +kernel

theorem checked373 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 373))) < 0 := by
  change evalPreparedRows rows (matrix 9 12428329035) < 0
  have eq : B373 = matrix 9 12428329035 := paddedMatrix_eq pad373
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B373 tag373 deg373 modelsChecked tagOK373, score373]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B374 : AdjMatrix 9 := paddedMatrix 9 217579975166804470759966
private def tag374 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 2, 6, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad374 : checkPaddedMatrix 9 12428853323 217579975166804470759966 = true := by decide +kernel
private theorem tagOK374 : checkTags B374 models tag374 = true := by decide +kernel
private theorem deg374 : degree B374 0 = 4 := by decide +kernel
private theorem score374 : evalTaggedGroups groups B374 tag374 = -7351388113546116618660144 := by decide +kernel

theorem checked374 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 374))) < 0 := by
  change evalPreparedRows rows (matrix 9 12428853323) < 0
  have eq : B374 = matrix 9 12428853323 := paddedMatrix_eq pad374
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B374 tag374 deg374 modelsChecked tagOK374, score374]
  decide +kernel

private def B375 : AdjMatrix 9 := paddedMatrix 9 217598457939692362269214
private def tag375 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 4, 1, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad375 : checkPaddedMatrix 9 12433113163 217598457939692362269214 = true := by decide +kernel
private theorem tagOK375 : checkTags B375 models tag375 = true := by decide +kernel
private theorem deg375 : degree B375 0 = 4 := by decide +kernel
private theorem score375 : evalTaggedGroups groups B375 tag375 = -9814911325751129921984880 := by decide +kernel

theorem checked375 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 375))) < 0 := by
  change evalPreparedRows rows (matrix 9 12433113163) < 0
  have eq : B375 = matrix 9 12433113163 := paddedMatrix_eq pad375
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B375 tag375 deg375 modelsChecked tagOK375, score375]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B376 : AdjMatrix 9 := paddedMatrix 9 217598529997294973354526
private def tag376 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (34028, [0, 5, 7, 3, 4, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad376 : checkPaddedMatrix 9 12433244235 217598529997294973354526 = true := by decide +kernel
private theorem tagOK376 : checkTags B376 models tag376 = true := by decide +kernel
private theorem deg376 : degree B376 0 = 4 := by decide +kernel
private theorem score376 : evalTaggedGroups groups B376 tag376 = -336854585937822782390352 := by decide +kernel

theorem checked376 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 376))) < 0 := by
  change evalPreparedRows rows (matrix 9 12433244235) < 0
  have eq : B376 = matrix 9 12433244235 := paddedMatrix_eq pad376
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B376 tag376 deg376 modelsChecked tagOK376, score376]
  decide +kernel

private def B377 : AdjMatrix 9 := paddedMatrix 9 217634736686490662109726
private def tag377 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36076, [0, 7, 5, 4, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad377 : checkPaddedMatrix 9 12440387659 217634736686490662109726 = true := by decide +kernel
private theorem tagOK377 : checkTags B377 models tag377 = true := by decide +kernel
private theorem deg377 : degree B377 0 = 4 := by decide +kernel
private theorem score377 : evalTaggedGroups groups B377 tag377 = -336853245384185352593184 := by decide +kernel

theorem checked377 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 377))) < 0 := by
  change evalPreparedRows rows (matrix 9 12440387659) < 0
  have eq : B377 = matrix 9 12440387659 := paddedMatrix_eq pad377
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B377 tag377 deg377 modelsChecked tagOK377, score377]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B378 : AdjMatrix 9 := paddedMatrix 9 217635315399042779218462
private def tag378 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (36076, [0, 7, 5, 4, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad378 : checkPaddedMatrix 9 12441436235 217635315399042779218462 = true := by decide +kernel
private theorem tagOK378 : checkTags B378 models tag378 = true := by decide +kernel
private theorem deg378 : degree B378 0 = 4 := by decide +kernel
private theorem score378 : evalTaggedGroups groups B378 tag378 = -22600215731881583497942848 := by decide +kernel

theorem checked378 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 378))) < 0 := by
  change evalPreparedRows rows (matrix 9 12441436235) < 0
  have eq : B378 = matrix 9 12441436235 := paddedMatrix_eq pad378
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B378 tag378 deg378 modelsChecked tagOK378, score378]
  decide +kernel

private def B379 : AdjMatrix 9 := paddedMatrix 9 217635459514239445008926
private def tag379 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 4, 1, 3, 2]), (36076, [0, 7, 5, 4, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 7, 6, 3, 1, 2, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad379 : checkPaddedMatrix 9 12441698379 217635459514239445008926 = true := by decide +kernel
private theorem tagOK379 : checkTags B379 models tag379 = true := by decide +kernel
private theorem deg379 : degree B379 0 = 4 := by decide +kernel
private theorem score379 : evalTaggedGroups groups B379 tag379 = -6239351991707447749163424 := by decide +kernel

theorem checked379 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 379))) < 0 := by
  change evalPreparedRows rows (matrix 9 12441698379) < 0
  have eq : B379 = matrix 9 12441698379 := paddedMatrix_eq pad379
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B379 tag379 deg379 modelsChecked tagOK379, score379]
  decide +kernel

end DegreeFourStarNinetyOne
