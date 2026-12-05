import Erdos23Certificate89H7SmallNumeric054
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

private theorem matrix54 : B54 = Erdos23Enumeration.matrix 7 0x41b13 := core_matrix 7 0x41b13
private theorem symmetric54 : Symmetric B54 := by
  change ∀ a b : Fin 7, B54 a b = B54 b a
  decide +kernel

private theorem footprints54_2 : checkFootprintTags B54 2 tags54_2 = true := by decide +kernel
private theorem labels54_2 : checkTagLabels models2 tags54_2 = true := by decide +kernel

private theorem footprints54_3 : checkFootprintTags B54 3 tags54_3 = true := by decide +kernel
private theorem labels54_3 : checkTagLabels models3 tags54_3 = true := by decide +kernel

theorem checked29_54 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x41b13) = (1896003151224906060954646444800) := by
  rw [← matrix54, ← score_eq29 B54 symmetric54 tags54_3 footprints54_3 labels54_3]
  exact value29_54

theorem checked37_54 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x41b13) = (2280431749169613002449632854400) := by
  rw [← matrix54, ← score_eq37 B54 symmetric54 tags54_3 footprints54_3 labels54_3]
  exact value37_54

theorem checked48_54 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x41b13) = (2228611807838111134411785120000) := by
  rw [← matrix54, ← score_eq48 B54 symmetric54 tags54_3 footprints54_3 labels54_3]
  exact value48_54

theorem checked49_54 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x41b13) = (274725913642359331376823984000) := by
  rw [← matrix54, ← score_eq49 B54 symmetric54 tags54_2 footprints54_2 labels54_2]
  exact value49_54

theorem checked51_54 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x41b13) = (551308971522440724753236630400) := by
  rw [← matrix54, ← score_eq51 B54 symmetric54 tags54_2 footprints54_2 labels54_2]
  exact value51_54

end Erdos23Certificate89H7Small
