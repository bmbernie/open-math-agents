import Erdos23Certificate89H7SmallNumeric088
import Erdos23Certificate89H7SmallNumeric092
import Erdos23Certificate89H7SmallNumeric019
import Erdos23Certificate89H7SmallNumeric025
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

private theorem matrix88 : B88 = Erdos23Enumeration.matrix 7 0x1005b3 := core_matrix 7 0x1005b3
private theorem symmetric88 : Symmetric B88 := by
  change ∀ a b : Fin 7, B88 a b = B88 b a
  decide +kernel

private theorem footprints88_2 : checkFootprintTags B88 2 tags88_2 = true := by decide +kernel
private theorem labels88_2 : checkTagLabels models2 tags88_2 = true := by decide +kernel

private theorem footprints88_3 : checkFootprintTags B88 3 tags88_3 = true := by decide +kernel
private theorem labels88_3 : checkTagLabels models3 tags88_3 = true := by decide +kernel

theorem checked29_88 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1005b3) = (2752550364671477986672073001600) := by
  rw [← matrix88, ← score_eq29 B88 symmetric88 tags88_3 footprints88_3 labels88_3]
  exact value29_88

theorem checked37_88 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1005b3) = (5048605079520700636377668275200) := by
  rw [← matrix88, ← score_eq37 B88 symmetric88 tags88_3 footprints88_3 labels88_3]
  exact value37_88

theorem checked48_88 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1005b3) = (-3296047469591656659992888160000) := by
  rw [← matrix88, ← score_eq48 B88 symmetric88 tags88_3 footprints88_3 labels88_3]
  exact value48_88

theorem checked49_88 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1005b3) = (327299100086031205648635504000) := by
  rw [← matrix88, ← score_eq49 B88 symmetric88 tags88_2 footprints88_2 labels88_2]
  exact value49_88

theorem checked51_88 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1005b3) = (423253752293611051388738870400) := by
  rw [← matrix88, ← score_eq51 B88 symmetric88 tags88_2 footprints88_2 labels88_2]
  exact value51_88

private theorem matrix92 : B92 = Erdos23Enumeration.matrix 7 0x1009b3 := core_matrix 7 0x1009b3
private theorem symmetric92 : Symmetric B92 := by
  change ∀ a b : Fin 7, B92 a b = B92 b a
  decide +kernel

private theorem footprints92_2 : checkFootprintTags B92 2 tags92_2 = true := by decide +kernel
private theorem labels92_2 : checkTagLabels models2 tags92_2 = true := by decide +kernel

private theorem footprints92_3 : checkFootprintTags B92 3 tags92_3 = true := by decide +kernel
private theorem labels92_3 : checkTagLabels models3 tags92_3 = true := by decide +kernel

theorem checked29_92 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1009b3) = (-2805228072573916416831824112000) := by
  rw [← matrix92, ← score_eq29 B92 symmetric92 tags92_3 footprints92_3 labels92_3]
  exact value29_92

theorem checked37_92 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1009b3) = (-5270020537497303195666462096000) := by
  rw [← matrix92, ← score_eq37 B92 symmetric92 tags92_3 footprints92_3 labels92_3]
  exact value37_92

theorem checked48_92 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1009b3) = (5754820182510028022608865126400) := by
  rw [← matrix92, ← score_eq48 B92 symmetric92 tags92_3 footprints92_3 labels92_3]
  exact value48_92

theorem checked49_92 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1009b3) = (-1496660712762998491753979088000) := by
  rw [← matrix92, ← score_eq49 B92 symmetric92 tags92_2 footprints92_2 labels92_2]
  exact value49_92

theorem checked51_92 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1009b3) = (48849371297811242632919491200) := by
  rw [← matrix92, ← score_eq51 B92 symmetric92 tags92_2 footprints92_2 labels92_2]
  exact value51_92

private theorem matrix19 : B19 = Erdos23Enumeration.matrix 7 0x1044b := core_matrix 7 0x1044b
private theorem symmetric19 : Symmetric B19 := by
  change ∀ a b : Fin 7, B19 a b = B19 b a
  decide +kernel

private theorem footprints19_2 : checkFootprintTags B19 2 tags19_2 = true := by decide +kernel
private theorem labels19_2 : checkTagLabels models2 tags19_2 = true := by decide +kernel

private theorem footprints19_3 : checkFootprintTags B19 3 tags19_3 = true := by decide +kernel
private theorem labels19_3 : checkTagLabels models3 tags19_3 = true := by decide +kernel

theorem checked29_19 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1044b) = (4096438986398705548274405779200) := by
  rw [← matrix19, ← score_eq29 B19 symmetric19 tags19_3 footprints19_3 labels19_3]
  exact value29_19

theorem checked37_19 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1044b) = (-684112364784030758823399398400) := by
  rw [← matrix19, ← score_eq37 B19 symmetric19 tags19_3 footprints19_3 labels19_3]
  exact value37_19

theorem checked48_19 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1044b) = (2077122351783760109872132320000) := by
  rw [← matrix19, ← score_eq48 B19 symmetric19 tags19_3 footprints19_3 labels19_3]
  exact value48_19

theorem checked49_19 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1044b) = (391777028746416018898825248000) := by
  rw [← matrix19, ← score_eq49 B19 symmetric19 tags19_2 footprints19_2 labels19_2]
  exact value49_19

theorem checked51_19 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1044b) = (-916833761806787586186176505600) := by
  rw [← matrix19, ← score_eq51 B19 symmetric19 tags19_2 footprints19_2 labels19_2]
  exact value51_19

private theorem matrix25 : B25 = Erdos23Enumeration.matrix 7 0x88b := core_matrix 7 0x88b
private theorem symmetric25 : Symmetric B25 := by
  change ∀ a b : Fin 7, B25 a b = B25 b a
  decide +kernel

private theorem footprints25_2 : checkFootprintTags B25 2 tags25_2 = true := by decide +kernel
private theorem labels25_2 : checkTagLabels models2 tags25_2 = true := by decide +kernel

private theorem footprints25_3 : checkFootprintTags B25 3 tags25_3 = true := by decide +kernel
private theorem labels25_3 : checkTagLabels models3 tags25_3 = true := by decide +kernel

theorem checked29_25 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x88b) = (-3424574351099560995417533760000) := by
  rw [← matrix25, ← score_eq29 B25 symmetric25 tags25_3 footprints25_3 labels25_3]
  exact value29_25

theorem checked37_25 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x88b) = (-5770875889663880311558727654400) := by
  rw [← matrix25, ← score_eq37 B25 symmetric25 tags25_3 footprints25_3 labels25_3]
  exact value37_25

theorem checked48_25 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x88b) = (-3374448683975942402063498880000) := by
  rw [← matrix25, ← score_eq48 B25 symmetric25 tags25_3 footprints25_3 labels25_3]
  exact value48_25

theorem checked49_25 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x88b) = (-1539945070751477036920664160000) := by
  rw [← matrix25, ← score_eq49 B25 symmetric25 tags25_2 footprints25_2 labels25_2]
  exact value49_25

theorem checked51_25 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x88b) = (1000110595486073056884293472000) := by
  rw [← matrix25, ← score_eq51 B25 symmetric25 tags25_2 footprints25_2 labels25_2]
  exact value51_25

end Erdos23Certificate89H7Small
