import Erdos23Certificate89H7SmallNumeric041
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

private theorem matrix41 : B41 = Erdos23Enumeration.matrix 7 0x66113 := core_matrix 7 0x66113
private theorem symmetric41 : Symmetric B41 := by
  change ∀ a b : Fin 7, B41 a b = B41 b a
  decide +kernel

private theorem footprints41_2 : checkFootprintTags B41 2 tags41_2 = true := by decide +kernel
private theorem labels41_2 : checkTagLabels models2 tags41_2 = true := by decide +kernel

private theorem footprints41_3 : checkFootprintTags B41 3 tags41_3 = true := by decide +kernel
private theorem labels41_3 : checkTagLabels models3 tags41_3 = true := by decide +kernel

theorem checked29_41 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x66113) = (-1874310018779445781728658464000) := by
  rw [← matrix41, ← score_eq29 B41 symmetric41 tags41_3 footprints41_3 labels41_3]
  exact value29_41

theorem checked37_41 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x66113) = (-1836535505746707289983439411200) := by
  rw [← matrix41, ← score_eq37 B41 symmetric41 tags41_3 footprints41_3 labels41_3]
  exact value37_41

theorem checked48_41 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x66113) = (-3150697587703165960655077344000) := by
  rw [← matrix41, ← score_eq48 B41 symmetric41 tags41_3 footprints41_3 labels41_3]
  exact value48_41

theorem checked49_41 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x66113) = (-130712029925753343192779808000) := by
  rw [← matrix41, ← score_eq49 B41 symmetric41 tags41_2 footprints41_2 labels41_2]
  exact value49_41

theorem checked51_41 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x66113) = (-293724660036963912395546476800) := by
  rw [← matrix41, ← score_eq51 B41 symmetric41 tags41_2 footprints41_2 labels41_2]
  exact value51_41

end Erdos23Certificate89H7Small
