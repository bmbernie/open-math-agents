import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B404 : AdjMatrix 9 := paddedMatrix 9 330977109493092689789470
private def tag404 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 2, 3, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (36216, [0, 6, 7, 3, 2, 4, 1]), (101740, [0, 6, 8, 1, 2, 3, 4]), (36216, [0, 7, 8, 2, 1, 3, 4])]
  | _ => []

private theorem pad404 : checkPaddedMatrix 9 18884593739 330977109493092689789470 = true := by decide +kernel
private theorem tagOK404 : checkTags B404 models tag404 = true := by decide +kernel
private theorem deg404 : degree B404 0 = 4 := by decide +kernel
private theorem score404 : evalTaggedGroups groups B404 tag404 = -7405689998011260624391800 := by decide +kernel

theorem checked404 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 404))) < 0 := by
  change evalPreparedRows rows (matrix 9 18884593739) < 0
  have eq : B404 = matrix 9 18884593739 := paddedMatrix_eq pad404
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B404 tag404 deg404 modelsChecked tagOK404, score404]
  decide +kernel

private def B405 : AdjMatrix 9 := paddedMatrix 9 331218352052897237631518
private def tag405 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (36076, [0, 7, 6, 3, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad405 : checkPaddedMatrix 9 18937561163 331218352052897237631518 = true := by decide +kernel
private theorem tagOK405 : checkTags B405 models tag405 = true := by decide +kernel
private theorem deg405 : degree B405 0 = 4 := by decide +kernel
private theorem score405 : evalTaggedGroups groups B405 tag405 = -33192153562558782206054592 := by decide +kernel

theorem checked405 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 405))) < 0 := by
  change evalPreparedRows rows (matrix 9 18937561163) < 0
  have eq : B405 = matrix 9 18937561163 := paddedMatrix_eq pad405
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B405 tag405 deg405 modelsChecked tagOK405, score405]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B406 : AdjMatrix 9 := paddedMatrix 9 331218930765449354740254
private def tag406 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (36076, [0, 7, 6, 3, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad406 : checkPaddedMatrix 9 18938609739 331218930765449354740254 = true := by decide +kernel
private theorem tagOK406 : checkTags B406 models tag406 = true := by decide +kernel
private theorem deg406 : degree B406 0 = 4 := by decide +kernel
private theorem score406 : evalTaggedGroups groups B406 tag406 = -336846263720667156206208 := by decide +kernel

theorem checked406 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 406))) < 0 := by
  change evalPreparedRows rows (matrix 9 18938609739) < 0
  have eq : B406 = matrix 9 18938609739 := paddedMatrix_eq pad406
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B406 tag406 deg406 modelsChecked tagOK406, score406]
  decide +kernel

private def B407 : AdjMatrix 9 := paddedMatrix 9 340347333149585704223262
private def tag407 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 2, 4, 1, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33955, [0, 2, 4, 6, 7, 1, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (33955, [0, 2, 3, 8, 7, 1, 4])]
  | _ => []

private theorem pad407 : checkPaddedMatrix 9 19403391051 340347333149585704223262 = true := by decide +kernel
private theorem tagOK407 : checkTags B407 models tag407 = true := by decide +kernel
private theorem deg407 : degree B407 0 = 4 := by decide +kernel
private theorem score407 : evalTaggedGroups groups B407 tag407 = -336852506831781995445888 := by decide +kernel

theorem checked407 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 407))) < 0 := by
  change evalPreparedRows rows (matrix 9 19403391051) < 0
  have eq : B407 = matrix 9 19403391051 := paddedMatrix_eq pad407
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B407 tag407 deg407 modelsChecked tagOK407, score407]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B408 : AdjMatrix 9 := paddedMatrix 9 358960128950375868121630
private def tag408 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101740, [0, 8, 6, 1, 4, 2, 3]), (36216, [0, 8, 7, 2, 1, 3, 4])]
  | _ => []

private theorem pad408 : checkPaddedMatrix 9 20414269515 358960128950375868121630 = true := by decide +kernel
private theorem tagOK408 : checkTags B408 models tag408 = true := by decide +kernel
private theorem deg408 : degree B408 0 = 4 := by decide +kernel
private theorem score408 : evalTaggedGroups groups B408 tag408 = -336858709557076520187888 := by decide +kernel

theorem checked408 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 408))) < 0 := by
  change evalPreparedRows rows (matrix 9 20414269515) < 0
  have eq : B408 = matrix 9 20414269515 := paddedMatrix_eq pad408
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B408 tag408 deg408 modelsChecked tagOK408, score408]
  decide +kernel

private def B409 : AdjMatrix 9 := paddedMatrix 9 359292139313302627222046
private def tag409 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 3, 2]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36076, [0, 8, 6, 4, 2, 3, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad409 : checkPaddedMatrix 9 20489715787 359292139313302627222046 = true := by decide +kernel
private theorem tagOK409 : checkTags B409 models tag409 = true := by decide +kernel
private theorem deg409 : degree B409 0 = 4 := by decide +kernel
private theorem score409 : evalTaggedGroups groups B409 tag409 = -336852277828877884855392 := by decide +kernel

theorem checked409 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 409))) < 0 := by
  change evalPreparedRows rows (matrix 9 20489715787) < 0
  have eq : B409 = matrix 9 20489715787 := paddedMatrix_eq pad409
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B409 tag409 deg409 modelsChecked tagOK409, score409]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B410 : AdjMatrix 9 := paddedMatrix 9 359310586057376370262558
private def tag410 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 2, 3, 1]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 2, 3, 1]), (36076, [0, 8, 6, 4, 2, 3, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad410 : checkPaddedMatrix 9 20493910091 359310586057376370262558 = true := by decide +kernel
private theorem tagOK410 : checkTags B410 models tag410 = true := by decide +kernel
private theorem deg410 : degree B410 0 = 4 := by decide +kernel
private theorem score410 : evalTaggedGroups groups B410 tag410 = -336856517430557438100384 := by decide +kernel

theorem checked410 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 410))) < 0 := by
  change evalPreparedRows rows (matrix 9 20493910091) < 0
  have eq : B410 = matrix 9 20493910091 := paddedMatrix_eq pad410
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B410 tag410 deg410 modelsChecked tagOK410, score410]
  decide +kernel

private def B411 : AdjMatrix 9 := paddedMatrix 9 359589588557891566371358
private def tag411 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36076, [0, 7, 6, 4, 1, 3, 2]), (36076, [0, 8, 6, 4, 2, 3, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad411 : checkPaddedMatrix 9 20556824651 359589588557891566371358 = true := by decide +kernel
private theorem tagOK411 : checkTags B411 models tag411 = true := by decide +kernel
private theorem deg411 : degree B411 0 = 4 := by decide +kernel
private theorem score411 : evalTaggedGroups groups B411 tag411 = -336840669268509081309264 := by decide +kernel

theorem checked411 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 411))) < 0 := by
  change evalPreparedRows rows (matrix 9 20556824651) < 0
  have eq : B411 = matrix 9 20556824651 := paddedMatrix_eq pad411
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B411 tag411 deg411 modelsChecked tagOK411, score411]
  decide +kernel

end DegreeFourStarNinetyOne
