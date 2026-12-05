import Erdos23Certificate89H7SmallNumeric017
import Erdos23Certificate89H7SmallNumeric018
import Erdos23Certificate89H7SmallNumeric053
import Erdos23Certificate89H7SmallNumeric055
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

private theorem matrix17 : B17 = Erdos23Enumeration.matrix 7 0x44b := core_matrix 7 0x44b
private theorem symmetric17 : Symmetric B17 := by
  change ∀ a b : Fin 7, B17 a b = B17 b a
  decide +kernel

private theorem footprints17_2 : checkFootprintTags B17 2 tags17_2 = true := by decide +kernel
private theorem labels17_2 : checkTagLabels models2 tags17_2 = true := by decide +kernel

private theorem footprints17_3 : checkFootprintTags B17 3 tags17_3 = true := by decide +kernel
private theorem labels17_3 : checkTagLabels models3 tags17_3 = true := by decide +kernel

theorem checked29_17 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x44b) = (0) := by
  rw [← matrix17, ← score_eq29 B17 symmetric17 tags17_3 footprints17_3 labels17_3]
  exact value29_17

theorem checked37_17 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x44b) = (34371376161072995587371421824000) := by
  rw [← matrix17, ← score_eq37 B17 symmetric17 tags17_3 footprints17_3 labels17_3]
  exact value37_17

theorem checked48_17 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x44b) = (1993683668599493818711017408000) := by
  rw [← matrix17, ← score_eq48 B17 symmetric17 tags17_3 footprints17_3 labels17_3]
  exact value48_17

theorem checked49_17 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x44b) = (7371682749161474449386653280000) := by
  rw [← matrix17, ← score_eq49 B17 symmetric17 tags17_2 footprints17_2 labels17_2]
  exact value49_17

theorem checked51_17 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x44b) = (-1581283319396060949363658656000) := by
  rw [← matrix17, ← score_eq51 B17 symmetric17 tags17_2 footprints17_2 labels17_2]
  exact value51_17

private theorem matrix18 : B18 = Erdos23Enumeration.matrix 7 0x844b := core_matrix 7 0x844b
private theorem symmetric18 : Symmetric B18 := by
  change ∀ a b : Fin 7, B18 a b = B18 b a
  decide +kernel

private theorem footprints18_2 : checkFootprintTags B18 2 tags18_2 = true := by decide +kernel
private theorem labels18_2 : checkTagLabels models2 tags18_2 = true := by decide +kernel

private theorem footprints18_3 : checkFootprintTags B18 3 tags18_3 = true := by decide +kernel
private theorem labels18_3 : checkTagLabels models3 tags18_3 = true := by decide +kernel

theorem checked29_18 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x844b) = (0) := by
  rw [← matrix18, ← score_eq29 B18 symmetric18 tags18_3 footprints18_3 labels18_3]
  exact value29_18

theorem checked37_18 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x844b) = (0) := by
  rw [← matrix18, ← score_eq37 B18 symmetric18 tags18_3 footprints18_3 labels18_3]
  exact value37_18

theorem checked48_18 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x844b) = (-5199001831660671585484807104000) := by
  rw [← matrix18, ← score_eq48 B18 symmetric18 tags18_3 footprints18_3 labels18_3]
  exact value48_18

theorem checked49_18 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x844b) = (0) := by
  rw [← matrix18, ← score_eq49 B18 symmetric18 tags18_2 footprints18_2 labels18_2]
  exact value49_18

theorem checked51_18 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x844b) = (11584066555074668790892680000000) := by
  rw [← matrix18, ← score_eq51 B18 symmetric18 tags18_2 footprints18_2 labels18_2]
  exact value51_18

private theorem matrix53 : B53 = Erdos23Enumeration.matrix 7 0x31b13 := core_matrix 7 0x31b13
private theorem symmetric53 : Symmetric B53 := by
  change ∀ a b : Fin 7, B53 a b = B53 b a
  decide +kernel

private theorem footprints53_2 : checkFootprintTags B53 2 tags53_2 = true := by decide +kernel
private theorem labels53_2 : checkTagLabels models2 tags53_2 = true := by decide +kernel

private theorem footprints53_3 : checkFootprintTags B53 3 tags53_3 = true := by decide +kernel
private theorem labels53_3 : checkTagLabels models3 tags53_3 = true := by decide +kernel

theorem checked29_53 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x31b13) = (-4743667179364798752158004883200) := by
  rw [← matrix53, ← score_eq29 B53 symmetric53 tags53_3 footprints53_3 labels53_3]
  exact value29_53

theorem checked37_53 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x31b13) = (-6851466903284180531361981388800) := by
  rw [← matrix53, ← score_eq37 B53 symmetric53 tags53_3 footprints53_3 labels53_3]
  exact value37_53

theorem checked48_53 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x31b13) = (1011707553608543270193772780800) := by
  rw [← matrix53, ← score_eq48 B53 symmetric53 tags53_3 footprints53_3 labels53_3]
  exact value48_53

theorem checked49_53 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x31b13) = (-504227422663467228318013344000) := by
  rw [← matrix53, ← score_eq49 B53 symmetric53 tags53_2 footprints53_2 labels53_2]
  exact value49_53

theorem checked51_53 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x31b13) = (-172187017009335491655310156800) := by
  rw [← matrix53, ← score_eq51 B53 symmetric53 tags53_2 footprints53_2 labels53_2]
  exact value51_53

private theorem matrix55 : B55 = Erdos23Enumeration.matrix 7 0x49b13 := core_matrix 7 0x49b13
private theorem symmetric55 : Symmetric B55 := by
  change ∀ a b : Fin 7, B55 a b = B55 b a
  decide +kernel

private theorem footprints55_2 : checkFootprintTags B55 2 tags55_2 = true := by decide +kernel
private theorem labels55_2 : checkTagLabels models2 tags55_2 = true := by decide +kernel

private theorem footprints55_3 : checkFootprintTags B55 3 tags55_3 = true := by decide +kernel
private theorem labels55_3 : checkTagLabels models3 tags55_3 = true := by decide +kernel

theorem checked29_55 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x49b13) = (1892720181681372019546603756800) := by
  rw [← matrix55, ← score_eq29 B55 symmetric55 tags55_3 footprints55_3 labels55_3]
  exact value29_55

theorem checked37_55 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x49b13) = (2412037028671119280051675084800) := by
  rw [← matrix55, ← score_eq37 B55 symmetric55 tags55_3 footprints55_3 labels55_3]
  exact value37_55

theorem checked48_55 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x49b13) = (-685447948929108513493101187200) := by
  rw [← matrix55, ← score_eq48 B55 symmetric55 tags55_3 footprints55_3 labels55_3]
  exact value48_55

theorem checked49_55 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x49b13) = (-93168170110890296263971360000) := by
  rw [← matrix55, ← score_eq49 B55 symmetric55 tags55_2 footprints55_2 labels55_2]
  exact value49_55

theorem checked51_55 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x49b13) = (565107310854620666759713363200) := by
  rw [← matrix55, ← score_eq51 B55 symmetric55 tags55_2 footprints55_2 labels55_2]
  exact value51_55

end Erdos23Certificate89H7Small
