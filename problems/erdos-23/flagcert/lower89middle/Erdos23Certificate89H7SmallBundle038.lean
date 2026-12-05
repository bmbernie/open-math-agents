import Erdos23Certificate89H7SmallNumeric038
import Erdos23Certificate89H7SmallNumeric065
import Erdos23Certificate89H7SmallNumeric069
import Erdos23Certificate89H7SmallNumeric079
import Erdos23Certificate89H7SmallProof29
import Erdos23Certificate89H7SmallProof37
import Erdos23Certificate89H7SmallProof48
import Erdos23Certificate89H7SmallProof49
import Erdos23Certificate89H7SmallProof51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration
open Erdos23Certificate89H8Core

private theorem matrix38 : B38 = Erdos23Enumeration.matrix 7 0x6113 := core_matrix 7 0x6113
private theorem symmetric38 : Symmetric B38 := by
  change ∀ a b : Fin 7, B38 a b = B38 b a
  decide +kernel

private theorem footprints38_2 : checkFootprintTags B38 2 tags38_2 = true := by decide +kernel
private theorem labels38_2 : checkTagLabels models2 tags38_2 = true := by decide +kernel

private theorem footprints38_3 : checkFootprintTags B38 3 tags38_3 = true := by decide +kernel
private theorem labels38_3 : checkTagLabels models3 tags38_3 = true := by decide +kernel

theorem checked29_38 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x6113) = (3604358412089000213862969216000) := by
  rw [← matrix38, ← score_eq29 B38 symmetric38 tags38_3 footprints38_3 labels38_3]
  exact value29_38

theorem checked37_38 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x6113) = (-2636220231730860935589989683200) := by
  rw [← matrix38, ← score_eq37 B38 symmetric38 tags38_3 footprints38_3 labels38_3]
  exact value37_38

theorem checked48_38 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x6113) = (-3062533930435964873374711948800) := by
  rw [← matrix38, ← score_eq48 B38 symmetric38 tags38_3 footprints38_3 labels38_3]
  exact value48_38

theorem checked49_38 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x6113) = (166266040324896113860754496000) := by
  rw [← matrix38, ← score_eq49 B38 symmetric38 tags38_2 footprints38_2 labels38_2]
  exact value49_38

theorem checked51_38 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x6113) = (-1282858278438472668349374988800) := by
  rw [← matrix38, ← score_eq51 B38 symmetric38 tags38_2 footprints38_2 labels38_2]
  exact value51_38

private theorem matrix65 : B65 = Erdos23Enumeration.matrix 7 0x10473 := core_matrix 7 0x10473
private theorem symmetric65 : Symmetric B65 := by
  change ∀ a b : Fin 7, B65 a b = B65 b a
  decide +kernel

private theorem footprints65_2 : checkFootprintTags B65 2 tags65_2 = true := by decide +kernel
private theorem labels65_2 : checkTagLabels models2 tags65_2 = true := by decide +kernel

private theorem footprints65_3 : checkFootprintTags B65 3 tags65_3 = true := by decide +kernel
private theorem labels65_3 : checkTagLabels models3 tags65_3 = true := by decide +kernel

theorem checked29_65 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x10473) = (193781598709935348902155766400) := by
  rw [← matrix65, ← score_eq29 B65 symmetric65 tags65_3 footprints65_3 labels65_3]
  exact value29_65

theorem checked37_65 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x10473) = (-3398540754362475539347082784000) := by
  rw [← matrix65, ← score_eq37 B65 symmetric65 tags65_3 footprints65_3 labels65_3]
  exact value37_65

theorem checked48_65 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x10473) = (-1926333555432157387863550156800) := by
  rw [← matrix65, ← score_eq48 B65 symmetric65 tags65_3 footprints65_3 labels65_3]
  exact value48_65

theorem checked49_65 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x10473) = (-325176794371911316670689392000) := by
  rw [← matrix65, ← score_eq49 B65 symmetric65 tags65_2 footprints65_2 labels65_2]
  exact value49_65

theorem checked51_65 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x10473) = (-557253331811653260917315952000) := by
  rw [← matrix65, ← score_eq51 B65 symmetric65 tags65_2 footprints65_2 labels65_2]
  exact value51_65

private theorem matrix69 : B69 = Erdos23Enumeration.matrix 7 0x873 := core_matrix 7 0x873
private theorem symmetric69 : Symmetric B69 := by
  change ∀ a b : Fin 7, B69 a b = B69 b a
  decide +kernel

private theorem footprints69_2 : checkFootprintTags B69 2 tags69_2 = true := by decide +kernel
private theorem labels69_2 : checkTagLabels models2 tags69_2 = true := by decide +kernel

private theorem footprints69_3 : checkFootprintTags B69 3 tags69_3 = true := by decide +kernel
private theorem labels69_3 : checkTagLabels models3 tags69_3 = true := by decide +kernel

theorem checked29_69 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x873) = (-866279305912579178158872748800) := by
  rw [← matrix69, ← score_eq29 B69 symmetric69 tags69_3 footprints69_3 labels69_3]
  exact value29_69

theorem checked37_69 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x873) = (-3368934975157217783710787116800) := by
  rw [← matrix69, ← score_eq37 B69 symmetric69 tags69_3 footprints69_3 labels69_3]
  exact value37_69

theorem checked48_69 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x873) = (306878893393678357781504428800) := by
  rw [← matrix69, ← score_eq48 B69 symmetric69 tags69_3 footprints69_3 labels69_3]
  exact value48_69

theorem checked49_69 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x873) = (-388099806102229107008574144000) := by
  rw [← matrix69, ← score_eq49 B69 symmetric69 tags69_2 footprints69_2 labels69_2]
  exact value49_69

theorem checked51_69 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x873) = (434420447946039178993158451200) := by
  rw [← matrix69, ← score_eq51 B69 symmetric69 tags69_2 footprints69_2 labels69_2]
  exact value51_69

private theorem matrix79 : B79 = Erdos23Enumeration.matrix 7 0x24873 := core_matrix 7 0x24873
private theorem symmetric79 : Symmetric B79 := by
  change ∀ a b : Fin 7, B79 a b = B79 b a
  decide +kernel

private theorem footprints79_2 : checkFootprintTags B79 2 tags79_2 = true := by decide +kernel
private theorem labels79_2 : checkTagLabels models2 tags79_2 = true := by decide +kernel

private theorem footprints79_3 : checkFootprintTags B79 3 tags79_3 = true := by decide +kernel
private theorem labels79_3 : checkTagLabels models3 tags79_3 = true := by decide +kernel

theorem checked29_79 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x24873) = (1033910895007696203898375852800) := by
  rw [← matrix79, ← score_eq29 B79 symmetric79 tags79_3 footprints79_3 labels79_3]
  exact value29_79

theorem checked37_79 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x24873) = (-625702665993684145547766624000) := by
  rw [← matrix79, ← score_eq37 B79 symmetric79 tags79_3 footprints79_3 labels79_3]
  exact value37_79

theorem checked48_79 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x24873) = (-2749652604329978664685901702400) := by
  rw [← matrix79, ← score_eq48 B79 symmetric79 tags79_3 footprints79_3 labels79_3]
  exact value48_79

theorem checked49_79 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x24873) = (-803726944710589900319025168000) := by
  rw [← matrix79, ← score_eq49 B79 symmetric79 tags79_2 footprints79_2 labels79_2]
  exact value49_79

theorem checked51_79 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x24873) = (389479871070852015740256432000) := by
  rw [← matrix79, ← score_eq51 B79 symmetric79 tags79_2 footprints79_2 labels79_2]
  exact value51_79

end Erdos23Certificate89H7Small
