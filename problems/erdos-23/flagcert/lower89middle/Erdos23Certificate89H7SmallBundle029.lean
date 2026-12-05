import Erdos23Certificate89H7SmallNumeric029
import Erdos23Certificate89H7SmallNumeric076
import Erdos23Certificate89H7SmallNumeric045
import Erdos23Certificate89H7SmallNumeric027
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

private theorem matrix29 : B29 = Erdos23Enumeration.matrix 7 0x8108b := core_matrix 7 0x8108b
private theorem symmetric29 : Symmetric B29 := by
  change ∀ a b : Fin 7, B29 a b = B29 b a
  decide +kernel

private theorem footprints29_2 : checkFootprintTags B29 2 tags29_2 = true := by decide +kernel
private theorem labels29_2 : checkTagLabels models2 tags29_2 = true := by decide +kernel

private theorem footprints29_3 : checkFootprintTags B29 3 tags29_3 = true := by decide +kernel
private theorem labels29_3 : checkTagLabels models3 tags29_3 = true := by decide +kernel

theorem checked29_29 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8108b) = (-654141045511679354704528992000) := by
  rw [← matrix29, ← score_eq29 B29 symmetric29 tags29_3 footprints29_3 labels29_3]
  exact value29_29

theorem checked37_29 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8108b) = (1580449274097620061166790774400) := by
  rw [← matrix29, ← score_eq37 B29 symmetric29 tags29_3 footprints29_3 labels29_3]
  exact value37_29

theorem checked48_29 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8108b) = (1392456492246659127518473689600) := by
  rw [← matrix29, ← score_eq48 B29 symmetric29 tags29_3 footprints29_3 labels29_3]
  exact value48_29

theorem checked49_29 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8108b) = (3790740125291144107742352000) := by
  rw [← matrix29, ← score_eq49 B29 symmetric29 tags29_2 footprints29_2 labels29_2]
  exact value49_29

theorem checked51_29 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8108b) = (125093571170958986558433609600) := by
  rw [← matrix29, ← score_eq51 B29 symmetric29 tags29_2 footprints29_2 labels29_2]
  exact value51_29

private theorem matrix76 : B76 = Erdos23Enumeration.matrix 7 0x104073 := core_matrix 7 0x104073
private theorem symmetric76 : Symmetric B76 := by
  change ∀ a b : Fin 7, B76 a b = B76 b a
  decide +kernel

private theorem footprints76_2 : checkFootprintTags B76 2 tags76_2 = true := by decide +kernel
private theorem labels76_2 : checkTagLabels models2 tags76_2 = true := by decide +kernel

private theorem footprints76_3 : checkFootprintTags B76 3 tags76_3 = true := by decide +kernel
private theorem labels76_3 : checkTagLabels models3 tags76_3 = true := by decide +kernel

theorem checked29_76 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x104073) = (530868683900033734155571440000) := by
  rw [← matrix76, ← score_eq29 B76 symmetric76 tags76_3 footprints76_3 labels76_3]
  exact value29_76

theorem checked37_76 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x104073) = (4038824825622597323779935638400) := by
  rw [← matrix76, ← score_eq37 B76 symmetric76 tags76_3 footprints76_3 labels76_3]
  exact value37_76

theorem checked48_76 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x104073) = (2601126433509461384090614512000) := by
  rw [← matrix76, ← score_eq48 B76 symmetric76 tags76_3 footprints76_3 labels76_3]
  exact value48_76

theorem checked49_76 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x104073) = (375396343520873036489476272000) := by
  rw [← matrix76, ← score_eq49 B76 symmetric76 tags76_2 footprints76_2 labels76_2]
  exact value49_76

theorem checked51_76 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x104073) = (-495000131081337710463018384000) := by
  rw [← matrix76, ← score_eq51 B76 symmetric76 tags76_2 footprints76_2 labels76_2]
  exact value51_76

private theorem matrix45 : B45 = Erdos23Enumeration.matrix 7 0x8713 := core_matrix 7 0x8713
private theorem symmetric45 : Symmetric B45 := by
  change ∀ a b : Fin 7, B45 a b = B45 b a
  decide +kernel

private theorem footprints45_2 : checkFootprintTags B45 2 tags45_2 = true := by decide +kernel
private theorem labels45_2 : checkTagLabels models2 tags45_2 = true := by decide +kernel

private theorem footprints45_3 : checkFootprintTags B45 3 tags45_3 = true := by decide +kernel
private theorem labels45_3 : checkTagLabels models3 tags45_3 = true := by decide +kernel

theorem checked29_45 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8713) = (674621929831370734835557689600) := by
  rw [← matrix45, ← score_eq29 B45 symmetric45 tags45_3 footprints45_3 labels45_3]
  exact value29_45

theorem checked37_45 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8713) = (6537982615882448370861870633600) := by
  rw [← matrix45, ← score_eq37 B45 symmetric45 tags45_3 footprints45_3 labels45_3]
  exact value37_45

theorem checked48_45 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8713) = (267243250658997863016899193600) := by
  rw [← matrix45, ← score_eq48 B45 symmetric45 tags45_3 footprints45_3 labels45_3]
  exact value48_45

theorem checked49_45 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8713) = (669765406396875832644578208000) := by
  rw [← matrix45, ← score_eq49 B45 symmetric45 tags45_2 footprints45_2 labels45_2]
  exact value49_45

theorem checked51_45 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8713) = (-973602175819259888379532454400) := by
  rw [← matrix45, ← score_eq51 B45 symmetric45 tags45_2 footprints45_2 labels45_2]
  exact value51_45

private theorem matrix27 : B27 = Erdos23Enumeration.matrix 7 0x108b := core_matrix 7 0x108b
private theorem symmetric27 : Symmetric B27 := by
  change ∀ a b : Fin 7, B27 a b = B27 b a
  decide +kernel

private theorem footprints27_2 : checkFootprintTags B27 2 tags27_2 = true := by decide +kernel
private theorem labels27_2 : checkTagLabels models2 tags27_2 = true := by decide +kernel

private theorem footprints27_3 : checkFootprintTags B27 3 tags27_3 = true := by decide +kernel
private theorem labels27_3 : checkTagLabels models3 tags27_3 = true := by decide +kernel

theorem checked29_27 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x108b) = (537155568700823823529704710400) := by
  rw [← matrix27, ← score_eq29 B27 symmetric27 tags27_3 footprints27_3 labels27_3]
  exact value29_27

theorem checked37_27 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x108b) = (351755114303051438603926579200) := by
  rw [← matrix27, ← score_eq37 B27 symmetric27 tags27_3 footprints27_3 labels27_3]
  exact value37_27

theorem checked48_27 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x108b) = (-349477996729480462804448611200) := by
  rw [← matrix27, ← score_eq48 B27 symmetric27 tags27_3 footprints27_3 labels27_3]
  exact value48_27

theorem checked49_27 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x108b) = (-284028580335698554704972624000) := by
  rw [← matrix27, ← score_eq49 B27 symmetric27 tags27_2 footprints27_2 labels27_2]
  exact value49_27

theorem checked51_27 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x108b) = (342623225465358658250333904000) := by
  rw [← matrix27, ← score_eq51 B27 symmetric27 tags27_2 footprints27_2 labels27_2]
  exact value51_27

end Erdos23Certificate89H7Small
