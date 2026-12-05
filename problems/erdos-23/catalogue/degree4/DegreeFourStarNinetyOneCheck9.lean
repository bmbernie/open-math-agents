import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B18 : AdjMatrix 9 := paddedMatrix 9 28777792285146601636382
private def tag18 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad18 : checkPaddedMatrix 9 1712851019 28777792285146601636382 = true := by decide +kernel
private theorem tagOK18 : checkTags B18 models tag18 = true := by decide +kernel
private theorem deg18 : degree B18 0 = 4 := by decide +kernel
private theorem score18 : evalTaggedGroups groups B18 tag18 = -19946485060553477213194176 := by decide +kernel

theorem checked18 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 18))) < 0 := by
  change evalPreparedRows rows (matrix 9 1712851019) < 0
  have eq : B18 = matrix 9 1712851019 := paddedMatrix_eq pad18
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B18 tag18 deg18 modelsChecked tagOK18, score18]
  decide +kernel

private def B19 : AdjMatrix 9 := paddedMatrix 9 28814613711310576566814
private def tag19 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 4, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (36216, [0, 7, 6, 2, 3, 4, 1]), (36216, [0, 6, 8, 2, 1, 3, 4]), (36216, [0, 7, 8, 2, 1, 4, 3])]
  | _ => []

private theorem pad19 : checkPaddedMatrix 9 1721108555 28814613711310576566814 = true := by decide +kernel
private theorem tagOK19 : checkTags B19 models tag19 = true := by decide +kernel
private theorem deg19 : degree B19 0 = 4 := by decide +kernel
private theorem score19 : evalTaggedGroups groups B19 tag19 = -336859570693917946118880 := by decide +kernel

theorem checked19 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 19))) < 0 := by
  change evalPreparedRows rows (matrix 9 1721108555) < 0
  have eq : B19 = matrix 9 1721108555 := paddedMatrix_eq pad19
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B19 tag19 deg19 modelsChecked tagOK19, score19]
  decide +kernel

end DegreeFourStarNinetyOne
