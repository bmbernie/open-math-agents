import Erdos23Certificate89H7SmallNumeric013
import Erdos23Certificate89H7SmallNumeric014
import Erdos23Certificate89H7SmallNumeric015
import Erdos23Certificate89H7SmallNumeric016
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

private theorem matrix13 : B13 = Erdos23Enumeration.matrix 7 0x1061 := core_matrix 7 0x1061
private theorem symmetric13 : Symmetric B13 := by
  change ∀ a b : Fin 7, B13 a b = B13 b a
  decide +kernel

private theorem footprints13_2 : checkFootprintTags B13 2 tags13_2 = true := by decide +kernel
private theorem labels13_2 : checkTagLabels models2 tags13_2 = true := by decide +kernel

private theorem footprints13_3 : checkFootprintTags B13 3 tags13_3 = true := by decide +kernel
private theorem labels13_3 : checkTagLabels models3 tags13_3 = true := by decide +kernel

theorem checked29_13 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1061) = (0) := by
  rw [← matrix13, ← score_eq29 B13 symmetric13 tags13_3 footprints13_3 labels13_3]
  exact value29_13

theorem checked37_13 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1061) = (4594211670076096121937930816000) := by
  rw [← matrix13, ← score_eq37 B13 symmetric13 tags13_3 footprints13_3 labels13_3]
  exact value37_13

theorem checked48_13 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1061) = (-484636867051102095767968608000) := by
  rw [← matrix13, ← score_eq48 B13 symmetric13 tags13_3 footprints13_3 labels13_3]
  exact value48_13

theorem checked49_13 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1061) = (-32377969583054223223499712000) := by
  rw [← matrix13, ← score_eq49 B13 symmetric13 tags13_2 footprints13_2 labels13_2]
  exact value49_13

theorem checked51_13 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1061) = (84435198226095522038258995200) := by
  rw [← matrix13, ← score_eq51 B13 symmetric13 tags13_2 footprints13_2 labels13_2]
  exact value51_13

private theorem matrix14 : B14 = Erdos23Enumeration.matrix 7 0x3 := core_matrix 7 0x3
private theorem symmetric14 : Symmetric B14 := by
  change ∀ a b : Fin 7, B14 a b = B14 b a
  decide +kernel

private theorem footprints14_2 : checkFootprintTags B14 2 tags14_2 = true := by decide +kernel
private theorem labels14_2 : checkTagLabels models2 tags14_2 = true := by decide +kernel

private theorem footprints14_3 : checkFootprintTags B14 3 tags14_3 = true := by decide +kernel
private theorem labels14_3 : checkTagLabels models3 tags14_3 = true := by decide +kernel

theorem checked29_14 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x3) = (0) := by
  rw [← matrix14, ← score_eq29 B14 symmetric14 tags14_3 footprints14_3 labels14_3]
  exact value29_14

theorem checked37_14 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x3) = (-7201997011544817358817102131200) := by
  rw [← matrix14, ← score_eq37 B14 symmetric14 tags14_3 footprints14_3 labels14_3]
  exact value37_14

theorem checked48_14 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x3) = (-762726576807973604579053593600) := by
  rw [← matrix14, ← score_eq48 B14 symmetric14 tags14_3 footprints14_3 labels14_3]
  exact value48_14

theorem checked49_14 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x3) = (510463447414351594480747584000) := by
  rw [← matrix14, ← score_eq49 B14 symmetric14 tags14_2 footprints14_2 labels14_2]
  exact value49_14

theorem checked51_14 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x3) = (42217599113047761019129497600) := by
  rw [← matrix14, ← score_eq51 B14 symmetric14 tags14_2 footprints14_2 labels14_2]
  exact value51_14

private theorem matrix15 : B15 = Erdos23Enumeration.matrix 7 0xb := core_matrix 7 0xb
private theorem symmetric15 : Symmetric B15 := by
  change ∀ a b : Fin 7, B15 a b = B15 b a
  decide +kernel

private theorem footprints15_2 : checkFootprintTags B15 2 tags15_2 = true := by decide +kernel
private theorem labels15_2 : checkTagLabels models2 tags15_2 = true := by decide +kernel

private theorem footprints15_3 : checkFootprintTags B15 3 tags15_3 = true := by decide +kernel
private theorem labels15_3 : checkTagLabels models3 tags15_3 = true := by decide +kernel

theorem checked29_15 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xb) = (0) := by
  rw [← matrix15, ← score_eq29 B15 symmetric15 tags15_3 footprints15_3 labels15_3]
  exact value29_15

theorem checked37_15 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xb) = (19066715587936819893429205574400) := by
  rw [← matrix15, ← score_eq37 B15 symmetric15 tags15_3 footprints15_3 labels15_3]
  exact value37_15

theorem checked48_15 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xb) = (1918945246244032682214697065600) := by
  rw [← matrix15, ← score_eq48 B15 symmetric15 tags15_3 footprints15_3 labels15_3]
  exact value48_15

theorem checked49_15 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xb) = (-878396267439133667434991088000) := by
  rw [← matrix15, ← score_eq49 B15 symmetric15 tags15_2 footprints15_2 labels15_2]
  exact value49_15

theorem checked51_15 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xb) = (593941605027620507492436201600) := by
  rw [← matrix15, ← score_eq51 B15 symmetric15 tags15_2 footprints15_2 labels15_2]
  exact value51_15

private theorem matrix16 : B16 = Erdos23Enumeration.matrix 7 0x4b := core_matrix 7 0x4b
private theorem symmetric16 : Symmetric B16 := by
  change ∀ a b : Fin 7, B16 a b = B16 b a
  decide +kernel

private theorem footprints16_2 : checkFootprintTags B16 2 tags16_2 = true := by decide +kernel
private theorem labels16_2 : checkTagLabels models2 tags16_2 = true := by decide +kernel

private theorem footprints16_3 : checkFootprintTags B16 3 tags16_3 = true := by decide +kernel
private theorem labels16_3 : checkTagLabels models3 tags16_3 = true := by decide +kernel

theorem checked29_16 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4b) = (0) := by
  rw [← matrix16, ← score_eq29 B16 symmetric16 tags16_3 footprints16_3 labels16_3]
  exact value29_16

theorem checked37_16 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4b) = (8703994931730108105215129856000) := by
  rw [← matrix16, ← score_eq37 B16 symmetric16 tags16_3 footprints16_3 labels16_3]
  exact value37_16

theorem checked48_16 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4b) = (4136711678775818336738782022400) := by
  rw [← matrix16, ← score_eq48 B16 symmetric16 tags16_3 footprints16_3 labels16_3]
  exact value48_16

theorem checked49_16 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4b) = (1317751824871909855006996032000) := by
  rw [← matrix16, ← score_eq49 B16 symmetric16 tags16_2 footprints16_2 labels16_2]
  exact value49_16

theorem checked51_16 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4b) = (-655079890506289383500856691200) := by
  rw [← matrix16, ← score_eq51 B16 symmetric16 tags16_2 footprints16_2 labels16_2]
  exact value51_16

end Erdos23Certificate89H7Small
