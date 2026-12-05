import Erdos23Certificate89H7SmallNumeric106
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

private theorem matrix106 : B106 = Erdos23Enumeration.matrix 7 0xce5b3 := core_matrix 7 0xce5b3
private theorem symmetric106 : Symmetric B106 := by
  change ∀ a b : Fin 7, B106 a b = B106 b a
  decide +kernel

private theorem footprints106_2 : checkFootprintTags B106 2 tags106_2 = true := by decide +kernel
private theorem labels106_2 : checkTagLabels models2 tags106_2 = true := by decide +kernel

private theorem footprints106_3 : checkFootprintTags B106 3 tags106_3 = true := by decide +kernel
private theorem labels106_3 : checkTagLabels models3 tags106_3 = true := by decide +kernel

theorem checked29_106 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xce5b3) = (0) := by
  rw [← matrix106, ← score_eq29 B106 symmetric106 tags106_3 footprints106_3 labels106_3]
  exact value29_106

theorem checked37_106 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xce5b3) = (0) := by
  rw [← matrix106, ← score_eq37 B106 symmetric106 tags106_3 footprints106_3 labels106_3]
  exact value37_106

theorem checked48_106 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xce5b3) = (-961175974165944002969069952000) := by
  rw [← matrix106, ← score_eq48 B106 symmetric106 tags106_3 footprints106_3 labels106_3]
  exact value48_106

theorem checked49_106 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xce5b3) = (0) := by
  rw [← matrix106, ← score_eq49 B106 symmetric106 tags106_2 footprints106_2 labels106_2]
  exact value49_106

theorem checked51_106 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xce5b3) = (-3424854459761206425133488000000) := by
  rw [← matrix106, ← score_eq51 B106 symmetric106 tags106_2 footprints106_2 labels106_2]
  exact value51_106

end Erdos23Certificate89H7Small
