import Erdos23Certificate89H7SmallNumeric046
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

private theorem matrix46 : B46 = Erdos23Enumeration.matrix 7 0x10713 := core_matrix 7 0x10713
private theorem symmetric46 : Symmetric B46 := by
  change ∀ a b : Fin 7, B46 a b = B46 b a
  decide +kernel

private theorem footprints46_2 : checkFootprintTags B46 2 tags46_2 = true := by decide +kernel
private theorem labels46_2 : checkTagLabels models2 tags46_2 = true := by decide +kernel

private theorem footprints46_3 : checkFootprintTags B46 3 tags46_3 = true := by decide +kernel
private theorem labels46_3 : checkTagLabels models3 tags46_3 = true := by decide +kernel

theorem checked29_46 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x10713) = (25712583628479413679588960000) := by
  rw [← matrix46, ← score_eq29 B46 symmetric46 tags46_3 footprints46_3 labels46_3]
  exact value29_46

theorem checked37_46 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x10713) = (3561814673124411597657324422400) := by
  rw [← matrix46, ← score_eq37 B46 symmetric46 tags46_3 footprints46_3 labels46_3]
  exact value37_46

theorem checked48_46 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x10713) = (1396860221739739043392680220800) := by
  rw [← matrix46, ← score_eq48 B46 symmetric46 tags46_3 footprints46_3 labels46_3]
  exact value48_46

theorem checked49_46 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x10713) = (713825670052156370924099808000) := by
  rw [← matrix46, ← score_eq49 B46 symmetric46 tags46_2 footprints46_2 labels46_2]
  exact value49_46

theorem checked51_46 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x10713) = (211507817750897078867604825600) := by
  rw [← matrix46, ← score_eq51 B46 symmetric46 tags46_2 footprints46_2 labels46_2]
  exact value51_46

end Erdos23Certificate89H7Small
