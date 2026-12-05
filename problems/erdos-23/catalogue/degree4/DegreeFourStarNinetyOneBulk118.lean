import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B236 : AdjMatrix 9 := paddedMatrix 9 141874703653103336899102
private def tag236 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 4, 3]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101752, [0, 7, 6, 2, 3, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad236 : checkPaddedMatrix 9 8100644939 141874703653103336899102 = true := by decide +kernel
private theorem tagOK236 : checkTags B236 models tag236 = true := by decide +kernel
private theorem deg236 : degree B236 0 = 4 := by decide +kernel
private theorem score236 : evalTaggedGroups groups B236 tag236 = -3064901446205528665923360 := by decide +kernel

theorem checked236 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 236))) < 0 := by
  change evalPreparedRows rows (matrix 9 8100644939) < 0
  have eq : B236 = matrix 9 8100644939 := paddedMatrix_eq pad236
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B236 tag236 deg236 modelsChecked tagOK236, score236]
  decide +kernel

private def B237 : AdjMatrix 9 := paddedMatrix 9 141892643957736080802334
private def tag237 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 4, 5, 1, 2]), (101606, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 4, 7, 3, 6, 1, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad237 : checkPaddedMatrix 9 8103927883 141892643957736080802334 = true := by decide +kernel
private theorem tagOK237 : checkTags B237 models tag237 = true := by decide +kernel
private theorem deg237 : degree B237 0 = 4 := by decide +kernel
private theorem score237 : evalTaggedGroups groups B237 tag237 = -336853440737199419688864 := by decide +kernel

theorem checked237 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 237))) < 0 := by
  change evalPreparedRows rows (matrix 9 8103927883) < 0
  have eq : B237 = matrix 9 8103927883 := paddedMatrix_eq pad237
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B237 tag237 deg237 modelsChecked tagOK237, score237]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B238 : AdjMatrix 9 := paddedMatrix 9 141892715804219608023582
private def tag238 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 4, 3]), (36066, [0, 7, 1, 5, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101880, [0, 8, 6, 2, 4, 1, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad238 : checkPaddedMatrix 9 8104052811 141892715804219608023582 = true := by decide +kernel
private theorem tagOK238 : checkTags B238 models tag238 = true := by decide +kernel
private theorem deg238 : degree B238 0 = 4 := by decide +kernel
private theorem score238 : evalTaggedGroups groups B238 tag238 = -11627852915615522253571728 := by decide +kernel

theorem checked238 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 238))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104052811) < 0
  have eq : B238 = matrix 9 8104052811 := paddedMatrix_eq pad238
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B238 tag238 deg238 modelsChecked tagOK238, score238]
  decide +kernel

private def B239 : AdjMatrix 9 := paddedMatrix 9 141892716156067632251422
private def tag239 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 3, 1, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 2, 3, 4, 1]), (36216, [0, 7, 5, 3, 2, 4, 1]), (101880, [0, 8, 5, 2, 3, 1, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101880, [0, 8, 6, 2, 4, 1, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad239 : checkPaddedMatrix 9 8104063051 141892716156067632251422 = true := by decide +kernel
private theorem tagOK239 : checkTags B239 models tag239 = true := by decide +kernel
private theorem deg239 : degree B239 0 = 4 := by decide +kernel
private theorem score239 : evalTaggedGroups groups B239 tag239 = -11074733653554837843328800 := by decide +kernel

theorem checked239 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 239))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104063051) < 0
  have eq : B239 = matrix 9 8104063051 := paddedMatrix_eq pad239
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B239 tag239 deg239 modelsChecked tagOK239, score239]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B240 : AdjMatrix 9 := paddedMatrix 9 141892716369368584700446
private def tag240 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 1, 2, 3]), (36216, [0, 7, 5, 4, 1, 3, 2]), (101880, [0, 8, 5, 1, 4, 2, 3]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101880, [0, 8, 6, 2, 4, 1, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad240 : checkPaddedMatrix 9 8104069195 141892716369368584700446 = true := by decide +kernel
private theorem tagOK240 : checkTags B240 models tag240 = true := by decide +kernel
private theorem deg240 : degree B240 0 = 4 := by decide +kernel
private theorem score240 : evalTaggedGroups groups B240 tag240 = -7845389950191857831240928 := by decide +kernel

theorem checked240 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 240))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104069195) < 0
  have eq : B240 = matrix 9 8104069195 := paddedMatrix_eq pad240
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B240 tag240 deg240 modelsChecked tagOK240, score240]
  decide +kernel

private def B241 : AdjMatrix 9 := paddedMatrix 9 141892787861822219108894
private def tag241 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 3, 4, 2]), (36066, [0, 7, 1, 5, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad241 : checkPaddedMatrix 9 8104183883 141892787861822219108894 = true := by decide +kernel
private theorem tagOK241 : checkTags B241 models tag241 = true := by decide +kernel
private theorem deg241 : degree B241 0 = 4 := by decide +kernel
private theorem score241 : evalTaggedGroups groups B241 tag241 = -12017275908520004192520144 := by decide +kernel

theorem checked241 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 241))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104183883) < 0
  have eq : B241 = matrix 9 8104183883 := paddedMatrix_eq pad241
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B241 tag241 deg241 modelsChecked tagOK241, score241]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B242 : AdjMatrix 9 := paddedMatrix 9 141892788497339948335646
private def tag242 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36216, [0, 7, 5, 4, 2, 3, 1]), (101880, [0, 8, 5, 2, 4, 1, 3]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad242 : checkPaddedMatrix 9 8104202315 141892788497339948335646 = true := by decide +kernel
private theorem tagOK242 : checkTags B242 models tag242 = true := by decide +kernel
private theorem deg242 : degree B242 0 = 4 := by decide +kernel
private theorem score242 : evalTaggedGroups groups B242 tag242 = -7074303090873026013552816 := by decide +kernel

theorem checked242 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 242))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104202315) < 0
  have eq : B242 = matrix 9 8104202315 := paddedMatrix_eq pad242
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B242 tag242 deg242 modelsChecked tagOK242, score242]
  decide +kernel

private def B243 : AdjMatrix 9 := paddedMatrix 9 141892788638081723269662
private def tag243 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (34227, [0, 3, 4, 5, 7, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad243 : checkPaddedMatrix 9 8104206411 141892788638081723269662 = true := by decide +kernel
private theorem tagOK243 : checkTags B243 models tag243 = true := by decide +kernel
private theorem deg243 : degree B243 0 = 4 := by decide +kernel
private theorem score243 : evalTaggedGroups groups B243 tag243 = -15449810337570001431590496 := by decide +kernel

theorem checked243 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 243))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104206411) < 0
  have eq : B243 = matrix 9 8104206411 := paddedMatrix_eq pad243
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B243 tag243 deg243 modelsChecked tagOK243, score243]
  decide +kernel

end DegreeFourStarNinetyOne
