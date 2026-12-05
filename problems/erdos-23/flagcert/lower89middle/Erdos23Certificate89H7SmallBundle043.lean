import Erdos23Certificate89H7SmallNumeric043
import Erdos23Certificate89H7SmallNumeric052
import Erdos23Certificate89H7SmallNumeric022
import Erdos23Certificate89H7SmallNumeric028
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

private theorem matrix43 : B43 = Erdos23Enumeration.matrix 7 0x100313 := core_matrix 7 0x100313
private theorem symmetric43 : Symmetric B43 := by
  change ∀ a b : Fin 7, B43 a b = B43 b a
  decide +kernel

private theorem footprints43_2 : checkFootprintTags B43 2 tags43_2 = true := by decide +kernel
private theorem labels43_2 : checkTagLabels models2 tags43_2 = true := by decide +kernel

private theorem footprints43_3 : checkFootprintTags B43 3 tags43_3 = true := by decide +kernel
private theorem labels43_3 : checkTagLabels models3 tags43_3 = true := by decide +kernel

theorem checked29_43 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x100313) = (-2555102613230177024650914432000) := by
  rw [← matrix43, ← score_eq29 B43 symmetric43 tags43_3 footprints43_3 labels43_3]
  exact value29_43

theorem checked37_43 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x100313) = (-5996671359567949331270944560000) := by
  rw [← matrix43, ← score_eq37 B43 symmetric43 tags43_3 footprints43_3 labels43_3]
  exact value37_43

theorem checked48_43 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x100313) = (-304107701451196761439179936000) := by
  rw [← matrix43, ← score_eq48 B43 symmetric43 tags43_3 footprints43_3 labels43_3]
  exact value48_43

theorem checked49_43 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x100313) = (815712715530995008499609760000) := by
  rw [← matrix43, ← score_eq49 B43 symmetric43 tags43_2 footprints43_2 labels43_2]
  exact value49_43

theorem checked51_43 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x100313) = (-1064167782133998570831101376000) := by
  rw [← matrix43, ← score_eq51 B43 symmetric43 tags43_2 footprints43_2 labels43_2]
  exact value51_43

private theorem matrix52 : B52 = Erdos23Enumeration.matrix 7 0x11b13 := core_matrix 7 0x11b13
private theorem symmetric52 : Symmetric B52 := by
  change ∀ a b : Fin 7, B52 a b = B52 b a
  decide +kernel

private theorem footprints52_2 : checkFootprintTags B52 2 tags52_2 = true := by decide +kernel
private theorem labels52_2 : checkTagLabels models2 tags52_2 = true := by decide +kernel

private theorem footprints52_3 : checkFootprintTags B52 3 tags52_3 = true := by decide +kernel
private theorem labels52_3 : checkTagLabels models3 tags52_3 = true := by decide +kernel

theorem checked29_52 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x11b13) = (-1950614103691281371119535404800) := by
  rw [← matrix52, ← score_eq29 B52 symmetric52 tags52_3 footprints52_3 labels52_3]
  exact value29_52

theorem checked37_52 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x11b13) = (-712440556809551597355047596800) := by
  rw [← matrix52, ← score_eq37 B52 symmetric52 tags52_3 footprints52_3 labels52_3]
  exact value37_52

theorem checked48_52 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x11b13) = (2431814978268489162424412198400) := by
  rw [← matrix52, ← score_eq48 B52 symmetric52 tags52_3 footprints52_3 labels52_3]
  exact value48_52

theorem checked49_52 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x11b13) = (326333420805437748291969072000) := by
  rw [← matrix52, ← score_eq49 B52 symmetric52 tags52_2 footprints52_2 labels52_2]
  exact value49_52

theorem checked51_52 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x11b13) = (-278848234550177261545654108800) := by
  rw [← matrix52, ← score_eq51 B52 symmetric52 tags52_2 footprints52_2 labels52_2]
  exact value51_52

private theorem matrix22 : B22 = Erdos23Enumeration.matrix 7 0x2084b := core_matrix 7 0x2084b
private theorem symmetric22 : Symmetric B22 := by
  change ∀ a b : Fin 7, B22 a b = B22 b a
  decide +kernel

private theorem footprints22_2 : checkFootprintTags B22 2 tags22_2 = true := by decide +kernel
private theorem labels22_2 : checkTagLabels models2 tags22_2 = true := by decide +kernel

private theorem footprints22_3 : checkFootprintTags B22 3 tags22_3 = true := by decide +kernel
private theorem labels22_3 : checkTagLabels models3 tags22_3 = true := by decide +kernel

theorem checked29_22 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x2084b) = (-1532056977741388617404410694400) := by
  rw [← matrix22, ← score_eq29 B22 symmetric22 tags22_3 footprints22_3 labels22_3]
  exact value29_22

theorem checked37_22 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x2084b) = (-1531655957242976959384647148800) := by
  rw [← matrix22, ← score_eq37 B22 symmetric22 tags22_3 footprints22_3 labels22_3]
  exact value37_22

theorem checked48_22 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x2084b) = (-794477010369854439938828179200) := by
  rw [← matrix22, ← score_eq48 B22 symmetric22 tags22_3 footprints22_3 labels22_3]
  exact value48_22

theorem checked49_22 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x2084b) = (-1466249451903254575340185248000) := by
  rw [← matrix22, ← score_eq49 B22 symmetric22 tags22_2 footprints22_2 labels22_2]
  exact value49_22

theorem checked51_22 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x2084b) = (-292563821053431016752500006400) := by
  rw [← matrix22, ← score_eq51 B22 symmetric22 tags22_2 footprints22_2 labels22_2]
  exact value51_22

private theorem matrix28 : B28 = Erdos23Enumeration.matrix 7 0x4108b := core_matrix 7 0x4108b
private theorem symmetric28 : Symmetric B28 := by
  change ∀ a b : Fin 7, B28 a b = B28 b a
  decide +kernel

private theorem footprints28_2 : checkFootprintTags B28 2 tags28_2 = true := by decide +kernel
private theorem labels28_2 : checkTagLabels models2 tags28_2 = true := by decide +kernel

private theorem footprints28_3 : checkFootprintTags B28 3 tags28_3 = true := by decide +kernel
private theorem labels28_3 : checkTagLabels models3 tags28_3 = true := by decide +kernel

theorem checked29_28 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4108b) = (4550644438224659086665220560000) := by
  rw [← matrix28, ← score_eq29 B28 symmetric28 tags28_3 footprints28_3 labels28_3]
  exact value29_28

theorem checked37_28 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4108b) = (-6332774548271618845878652972800) := by
  rw [← matrix28, ← score_eq37 B28 symmetric28 tags28_3 footprints28_3 labels28_3]
  exact value37_28

theorem checked48_28 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4108b) = (1600459465711090902560740944000) := by
  rw [← matrix28, ← score_eq48 B28 symmetric28 tags28_3 footprints28_3 labels28_3]
  exact value48_28

theorem checked49_28 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4108b) = (164886936144047866573680240000) := by
  rw [← matrix28, ← score_eq49 B28 symmetric28 tags28_2 footprints28_2 labels28_2]
  exact value49_28

theorem checked51_28 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4108b) = (178758525470757635666058364800) := by
  rw [← matrix28, ← score_eq51 B28 symmetric28 tags28_2 footprints28_2 labels28_2]
  exact value51_28

end Erdos23Certificate89H7Small
