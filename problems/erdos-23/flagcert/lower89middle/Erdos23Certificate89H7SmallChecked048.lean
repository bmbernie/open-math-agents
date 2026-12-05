import Erdos23Certificate89H7SmallNumeric048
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

private theorem matrix48 : B48 = Erdos23Enumeration.matrix 7 0x100713 := core_matrix 7 0x100713
private theorem symmetric48 : Symmetric B48 := by
  change ∀ a b : Fin 7, B48 a b = B48 b a
  decide +kernel

private theorem footprints48_2 : checkFootprintTags B48 2 tags48_2 = true := by decide +kernel
private theorem labels48_2 : checkTagLabels models2 tags48_2 = true := by decide +kernel

private theorem footprints48_3 : checkFootprintTags B48 3 tags48_3 = true := by decide +kernel
private theorem labels48_3 : checkTagLabels models3 tags48_3 = true := by decide +kernel

theorem checked29_48 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x100713) = (582294787049009174106134044800) := by
  rw [← matrix48, ← score_eq29 B48 symmetric48 tags48_3 footprints48_3 labels48_3]
  exact value29_48

theorem checked37_48 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x100713) = (-669285467868656232585539856000) := by
  rw [← matrix48, ← score_eq37 B48 symmetric48 tags48_3 footprints48_3 labels48_3]
  exact value37_48

theorem checked48_48 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x100713) = (365251955056177348555166601600) := by
  rw [← matrix48, ← score_eq48 B48 symmetric48 tags48_3 footprints48_3 labels48_3]
  exact value48_48

theorem checked49_48 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x100713) = (503286694411793857594389360000) := by
  rw [← matrix48, ← score_eq49 B48 symmetric48 tags48_2 footprints48_2 labels48_2]
  exact value49_48

theorem checked51_48 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x100713) = (-540509981686145711803941840000) := by
  rw [← matrix48, ← score_eq51 B48 symmetric48 tags48_2 footprints48_2 labels48_2]
  exact value51_48

end Erdos23Certificate89H7Small
