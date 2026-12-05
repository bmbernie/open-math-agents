import Erdos23Certificate89H7SmallNumeric024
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

private theorem matrix24 : B24 = Erdos23Enumeration.matrix 7 0x8b := core_matrix 7 0x8b
private theorem symmetric24 : Symmetric B24 := by
  change ∀ a b : Fin 7, B24 a b = B24 b a
  decide +kernel

private theorem footprints24_2 : checkFootprintTags B24 2 tags24_2 = true := by decide +kernel
private theorem labels24_2 : checkTagLabels models2 tags24_2 = true := by decide +kernel

private theorem footprints24_3 : checkFootprintTags B24 3 tags24_3 = true := by decide +kernel
private theorem labels24_3 : checkTagLabels models3 tags24_3 = true := by decide +kernel

theorem checked29_24 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8b) = (582299853992409043255784342400) := by
  rw [← matrix24, ← score_eq29 B24 symmetric24 tags24_3 footprints24_3 labels24_3]
  exact value29_24

theorem checked37_24 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8b) = (3802089674281500853555408473600) := by
  rw [← matrix24, ← score_eq37 B24 symmetric24 tags24_3 footprints24_3 labels24_3]
  exact value37_24

theorem checked48_24 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8b) = (66837154013066557162593936000) := by
  rw [← matrix24, ← score_eq48 B24 symmetric24 tags24_3 footprints24_3 labels24_3]
  exact value48_24

theorem checked49_24 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8b) = (-631789648196759066041196400000) := by
  rw [← matrix24, ← score_eq49 B24 symmetric24 tags24_2 footprints24_2 labels24_2]
  exact value49_24

theorem checked51_24 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8b) = (481017585317646282192459849600) := by
  rw [← matrix24, ← score_eq51 B24 symmetric24 tags24_2 footprints24_2 labels24_2]
  exact value51_24

end Erdos23Certificate89H7Small
