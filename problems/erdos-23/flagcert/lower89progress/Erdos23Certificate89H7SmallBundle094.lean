import Erdos23Certificate89H7SmallNumeric094
import Erdos23Certificate89H7SmallNumeric095
import Erdos23Certificate89H7SmallNumeric096
import Erdos23Certificate89H7SmallNumeric097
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

private theorem matrix94 : B94 = Erdos23Enumeration.matrix 7 0x99b3 := core_matrix 7 0x99b3
private theorem symmetric94 : Symmetric B94 := by
  change ∀ a b : Fin 7, B94 a b = B94 b a
  decide +kernel

private theorem footprints94_2 : checkFootprintTags B94 2 tags94_2 = true := by decide +kernel
private theorem labels94_2 : checkTagLabels models2 tags94_2 = true := by decide +kernel

private theorem footprints94_3 : checkFootprintTags B94 3 tags94_3 = true := by decide +kernel
private theorem labels94_3 : checkTagLabels models3 tags94_3 = true := by decide +kernel

theorem checked29_94 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x99b3) = (-899828339454399108640293792000) := by
  rw [← matrix94, ← score_eq29 B94 symmetric94 tags94_3 footprints94_3 labels94_3]
  exact value29_94

theorem checked37_94 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x99b3) = (-2278329536911473672859481356800) := by
  rw [← matrix94, ← score_eq37 B94 symmetric94 tags94_3 footprints94_3 labels94_3]
  exact value37_94

theorem checked48_94 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x99b3) = (2805422450559042916901194156800) := by
  rw [← matrix94, ← score_eq48 B94 symmetric94 tags94_3 footprints94_3 labels94_3]
  exact value48_94

theorem checked49_94 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x99b3) = (-614758980076105754462070960000) := by
  rw [← matrix94, ← score_eq49 B94 symmetric94 tags94_2 footprints94_2 labels94_2]
  exact value49_94

theorem checked51_94 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x99b3) = (-365109231231080814045619497600) := by
  rw [← matrix94, ← score_eq51 B94 symmetric94 tags94_2 footprints94_2 labels94_2]
  exact value51_94

private theorem matrix95 : B95 = Erdos23Enumeration.matrix 7 0x119b3 := core_matrix 7 0x119b3
private theorem symmetric95 : Symmetric B95 := by
  change ∀ a b : Fin 7, B95 a b = B95 b a
  decide +kernel

private theorem footprints95_2 : checkFootprintTags B95 2 tags95_2 = true := by decide +kernel
private theorem labels95_2 : checkTagLabels models2 tags95_2 = true := by decide +kernel

private theorem footprints95_3 : checkFootprintTags B95 3 tags95_3 = true := by decide +kernel
private theorem labels95_3 : checkTagLabels models3 tags95_3 = true := by decide +kernel

theorem checked29_95 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x119b3) = (483721187902224768995429145600) := by
  rw [← matrix95, ← score_eq29 B95 symmetric95 tags95_3 footprints95_3 labels95_3]
  exact value29_95

theorem checked37_95 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x119b3) = (-502354103162008500581492160000) := by
  rw [← matrix95, ← score_eq37 B95 symmetric95 tags95_3 footprints95_3 labels95_3]
  exact value37_95

theorem checked48_95 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x119b3) = (-1893898610815112109805149907200) := by
  rw [← matrix95, ← score_eq48 B95 symmetric95 tags95_3 footprints95_3 labels95_3]
  exact value48_95

theorem checked49_95 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x119b3) = (1794042441003858670721349792000) := by
  rw [← matrix95, ← score_eq49 B95 symmetric95 tags95_2 footprints95_2 labels95_2]
  exact value49_95

theorem checked51_95 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x119b3) = (1482829547579420091338464531200) := by
  rw [← matrix95, ← score_eq51 B95 symmetric95 tags95_2 footprints95_2 labels95_2]
  exact value51_95

private theorem matrix96 : B96 = Erdos23Enumeration.matrix 7 0x319b3 := core_matrix 7 0x319b3
private theorem symmetric96 : Symmetric B96 := by
  change ∀ a b : Fin 7, B96 a b = B96 b a
  decide +kernel

private theorem footprints96_2 : checkFootprintTags B96 2 tags96_2 = true := by decide +kernel
private theorem labels96_2 : checkTagLabels models2 tags96_2 = true := by decide +kernel

private theorem footprints96_3 : checkFootprintTags B96 3 tags96_3 = true := by decide +kernel
private theorem labels96_3 : checkTagLabels models3 tags96_3 = true := by decide +kernel

theorem checked29_96 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x319b3) = (0) := by
  rw [← matrix96, ← score_eq29 B96 symmetric96 tags96_3 footprints96_3 labels96_3]
  exact value29_96

theorem checked37_96 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x319b3) = (0) := by
  rw [← matrix96, ← score_eq37 B96 symmetric96 tags96_3 footprints96_3 labels96_3]
  exact value37_96

theorem checked48_96 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x319b3) = (4740652222945989363785505888000) := by
  rw [← matrix96, ← score_eq48 B96 symmetric96 tags96_3 footprints96_3 labels96_3]
  exact value48_96

theorem checked49_96 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x319b3) = (0) := by
  rw [← matrix96, ← score_eq49 B96 symmetric96 tags96_2 footprints96_2 labels96_2]
  exact value49_96

theorem checked51_96 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x319b3) = (4532895608507479092088440000000) := by
  rw [← matrix96, ← score_eq51 B96 symmetric96 tags96_2 footprints96_2 labels96_2]
  exact value51_96

private theorem matrix97 : B97 = Erdos23Enumeration.matrix 7 0x499b3 := core_matrix 7 0x499b3
private theorem symmetric97 : Symmetric B97 := by
  change ∀ a b : Fin 7, B97 a b = B97 b a
  decide +kernel

private theorem footprints97_2 : checkFootprintTags B97 2 tags97_2 = true := by decide +kernel
private theorem labels97_2 : checkTagLabels models2 tags97_2 = true := by decide +kernel

private theorem footprints97_3 : checkFootprintTags B97 3 tags97_3 = true := by decide +kernel
private theorem labels97_3 : checkTagLabels models3 tags97_3 = true := by decide +kernel

theorem checked29_97 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x499b3) = (-1155966864613154663181776294400) := by
  rw [← matrix97, ← score_eq29 B97 symmetric97 tags97_3 footprints97_3 labels97_3]
  exact value29_97

theorem checked37_97 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x499b3) = (-4855930598299093129406124057600) := by
  rw [← matrix97, ← score_eq37 B97 symmetric97 tags97_3 footprints97_3 labels97_3]
  exact value37_97

theorem checked48_97 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x499b3) = (3408539178706926143049037929600) := by
  rw [← matrix97, ← score_eq48 B97 symmetric97 tags97_3 footprints97_3 labels97_3]
  exact value48_97

theorem checked49_97 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x499b3) = (281629913126494708704364128000) := by
  rw [← matrix97, ← score_eq49 B97 symmetric97 tags97_2 footprints97_2 labels97_2]
  exact value49_97

theorem checked51_97 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x499b3) = (-1170860668322862121128468806400) := by
  rw [← matrix97, ← score_eq51 B97 symmetric97 tags97_2 footprints97_2 labels97_2]
  exact value51_97

end Erdos23Certificate89H7Small
