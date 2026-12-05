import Erdos23Certificate89H7SmallNumeric039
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

private theorem matrix39 : B39 = Erdos23Enumeration.matrix 7 0xe113 := core_matrix 7 0xe113
private theorem symmetric39 : Symmetric B39 := by
  change ∀ a b : Fin 7, B39 a b = B39 b a
  decide +kernel

private theorem footprints39_2 : checkFootprintTags B39 2 tags39_2 = true := by decide +kernel
private theorem labels39_2 : checkTagLabels models2 tags39_2 = true := by decide +kernel

private theorem footprints39_3 : checkFootprintTags B39 3 tags39_3 = true := by decide +kernel
private theorem labels39_3 : checkTagLabels models3 tags39_3 = true := by decide +kernel

theorem checked29_39 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xe113) = (32822017233349535996382547200) := by
  rw [← matrix39, ← score_eq29 B39 symmetric39 tags39_3 footprints39_3 labels39_3]
  exact value29_39

theorem checked37_39 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xe113) = (-3505036158126151133362786339200) := by
  rw [← matrix39, ← score_eq37 B39 symmetric39 tags39_3 footprints39_3 labels39_3]
  exact value37_39

theorem checked48_39 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xe113) = (-1976797969004402916669677318400) := by
  rw [← matrix39, ← score_eq48 B39 symmetric39 tags39_3 footprints39_3 labels39_3]
  exact value48_39

theorem checked49_39 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xe113) = (-864901873441944886572885168000) := by
  rw [← matrix39, ← score_eq49 B39 symmetric39 tags39_2 footprints39_2 labels39_2]
  exact value49_39

theorem checked51_39 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xe113) = (-593166541004287533644586825600) := by
  rw [← matrix39, ← score_eq51 B39 symmetric39 tags39_2 footprints39_2 labels39_2]
  exact value51_39

end Erdos23Certificate89H7Small
