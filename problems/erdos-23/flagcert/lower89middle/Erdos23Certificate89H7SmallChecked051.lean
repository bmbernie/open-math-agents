import Erdos23Certificate89H7SmallNumeric051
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

private theorem matrix51 : B51 = Erdos23Enumeration.matrix 7 0x9b13 := core_matrix 7 0x9b13
private theorem symmetric51 : Symmetric B51 := by
  change ∀ a b : Fin 7, B51 a b = B51 b a
  decide +kernel

private theorem footprints51_2 : checkFootprintTags B51 2 tags51_2 = true := by decide +kernel
private theorem labels51_2 : checkTagLabels models2 tags51_2 = true := by decide +kernel

private theorem footprints51_3 : checkFootprintTags B51 3 tags51_3 = true := by decide +kernel
private theorem labels51_3 : checkTagLabels models3 tags51_3 = true := by decide +kernel

theorem checked29_51 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x9b13) = (699491875204907883050974560000) := by
  rw [← matrix51, ← score_eq29 B51 symmetric51 tags51_3 footprints51_3 labels51_3]
  exact value29_51

theorem checked37_51 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x9b13) = (-1111083929317249292894754988800) := by
  rw [← matrix51, ← score_eq37 B51 symmetric51 tags51_3 footprints51_3 labels51_3]
  exact value37_51

theorem checked48_51 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x9b13) = (1137207957409222351258488960000) := by
  rw [← matrix51, ← score_eq48 B51 symmetric51 tags51_3 footprints51_3 labels51_3]
  exact value48_51

theorem checked49_51 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x9b13) = (713365545788675549243291664000) := by
  rw [← matrix51, ← score_eq49 B51 symmetric51 tags51_2 footprints51_2 labels51_2]
  exact value49_51

theorem checked51_51 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x9b13) = (386808441409773653673294460800) := by
  rw [← matrix51, ← score_eq51 B51 symmetric51 tags51_2 footprints51_2 labels51_2]
  exact value51_51

end Erdos23Certificate89H7Small
