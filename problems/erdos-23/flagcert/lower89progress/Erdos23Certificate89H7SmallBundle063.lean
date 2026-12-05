import Erdos23Certificate89H7SmallNumeric063
import Erdos23Certificate89H7SmallNumeric064
import Erdos23Certificate89H7SmallNumeric077
import Erdos23Certificate89H7SmallNumeric080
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

private theorem matrix63 : B63 = Erdos23Enumeration.matrix 7 0x473 := core_matrix 7 0x473
private theorem symmetric63 : Symmetric B63 := by
  change ∀ a b : Fin 7, B63 a b = B63 b a
  decide +kernel

private theorem footprints63_2 : checkFootprintTags B63 2 tags63_2 = true := by decide +kernel
private theorem labels63_2 : checkTagLabels models2 tags63_2 = true := by decide +kernel

private theorem footprints63_3 : checkFootprintTags B63 3 tags63_3 = true := by decide +kernel
private theorem labels63_3 : checkTagLabels models3 tags63_3 = true := by decide +kernel

theorem checked29_63 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x473) = (608618336498443976412060460800) := by
  rw [← matrix63, ← score_eq29 B63 symmetric63 tags63_3 footprints63_3 labels63_3]
  exact value29_63

theorem checked37_63 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x473) = (-2330219429696442726992309760000) := by
  rw [← matrix63, ← score_eq37 B63 symmetric63 tags63_3 footprints63_3 labels63_3]
  exact value37_63

theorem checked48_63 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x473) = (-540669995872733346242287526400) := by
  rw [← matrix63, ← score_eq48 B63 symmetric63 tags63_3 footprints63_3 labels63_3]
  exact value48_63

theorem checked49_63 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x473) = (1134516552371934180647603328000) := by
  rw [← matrix63, ← score_eq49 B63 symmetric63 tags63_2 footprints63_2 labels63_2]
  exact value49_63

theorem checked51_63 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x473) = (-749604927128252161707302284800) := by
  rw [← matrix63, ← score_eq51 B63 symmetric63 tags63_2 footprints63_2 labels63_2]
  exact value51_63

private theorem matrix64 : B64 = Erdos23Enumeration.matrix 7 0x8473 := core_matrix 7 0x8473
private theorem symmetric64 : Symmetric B64 := by
  change ∀ a b : Fin 7, B64 a b = B64 b a
  decide +kernel

private theorem footprints64_2 : checkFootprintTags B64 2 tags64_2 = true := by decide +kernel
private theorem labels64_2 : checkTagLabels models2 tags64_2 = true := by decide +kernel

private theorem footprints64_3 : checkFootprintTags B64 3 tags64_3 = true := by decide +kernel
private theorem labels64_3 : checkTagLabels models3 tags64_3 = true := by decide +kernel

theorem checked29_64 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8473) = (271949458313858446381319136000) := by
  rw [← matrix64, ← score_eq29 B64 symmetric64 tags64_3 footprints64_3 labels64_3]
  exact value29_64

theorem checked37_64 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8473) = (8140917469133135313637430112000) := by
  rw [← matrix64, ← score_eq37 B64 symmetric64 tags64_3 footprints64_3 labels64_3]
  exact value37_64

theorem checked48_64 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8473) = (-361540902846692433882455222400) := by
  rw [← matrix64, ← score_eq48 B64 symmetric64 tags64_3 footprints64_3 labels64_3]
  exact value48_64

theorem checked49_64 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8473) = (602738191311767801736725664000) := by
  rw [← matrix64, ← score_eq49 B64 symmetric64 tags64_2 footprints64_2 labels64_2]
  exact value49_64

theorem checked51_64 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8473) = (-691122337913923600559638579200) := by
  rw [← matrix64, ← score_eq51 B64 symmetric64 tags64_2 footprints64_2 labels64_2]
  exact value51_64

private theorem matrix77 : B77 = Erdos23Enumeration.matrix 7 0x4873 := core_matrix 7 0x4873
private theorem symmetric77 : Symmetric B77 := by
  change ∀ a b : Fin 7, B77 a b = B77 b a
  decide +kernel

private theorem footprints77_2 : checkFootprintTags B77 2 tags77_2 = true := by decide +kernel
private theorem labels77_2 : checkTagLabels models2 tags77_2 = true := by decide +kernel

private theorem footprints77_3 : checkFootprintTags B77 3 tags77_3 = true := by decide +kernel
private theorem labels77_3 : checkTagLabels models3 tags77_3 = true := by decide +kernel

theorem checked29_77 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4873) = (21122113511455341146515353600) := by
  rw [← matrix77, ← score_eq29 B77 symmetric77 tags77_3 footprints77_3 labels77_3]
  exact value29_77

theorem checked37_77 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4873) = (-5999451765805381056016793241600) := by
  rw [← matrix77, ← score_eq37 B77 symmetric77 tags77_3 footprints77_3 labels77_3]
  exact value37_77

theorem checked48_77 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4873) = (-1248031792389490910419598534400) := by
  rw [← matrix77, ← score_eq48 B77 symmetric77 tags77_3 footprints77_3 labels77_3]
  exact value48_77

theorem checked49_77 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4873) = (-539494469976054464336846304000) := by
  rw [← matrix77, ← score_eq49 B77 symmetric77 tags77_2 footprints77_2 labels77_2]
  exact value49_77

theorem checked51_77 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4873) = (-188718090853815255462335020800) := by
  rw [← matrix77, ← score_eq51 B77 symmetric77 tags77_2 footprints77_2 labels77_2]
  exact value51_77

private theorem matrix80 : B80 = Erdos23Enumeration.matrix 7 0x34873 := core_matrix 7 0x34873
private theorem symmetric80 : Symmetric B80 := by
  change ∀ a b : Fin 7, B80 a b = B80 b a
  decide +kernel

private theorem footprints80_2 : checkFootprintTags B80 2 tags80_2 = true := by decide +kernel
private theorem labels80_2 : checkTagLabels models2 tags80_2 = true := by decide +kernel

private theorem footprints80_3 : checkFootprintTags B80 3 tags80_3 = true := by decide +kernel
private theorem labels80_3 : checkTagLabels models3 tags80_3 = true := by decide +kernel

theorem checked29_80 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x34873) = (-569456733647010245796017596800) := by
  rw [← matrix80, ← score_eq29 B80 symmetric80 tags80_3 footprints80_3 labels80_3]
  exact value29_80

theorem checked37_80 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x34873) = (-4305494841929612702251206480000) := by
  rw [← matrix80, ← score_eq37 B80 symmetric80 tags80_3 footprints80_3 labels80_3]
  exact value37_80

theorem checked48_80 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x34873) = (4553605954493032397786717337600) := by
  rw [← matrix80, ← score_eq48 B80 symmetric80 tags80_3 footprints80_3 labels80_3]
  exact value48_80

theorem checked49_80 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x34873) = (-994431140146690074512693856000) := by
  rw [← matrix80, ← score_eq49 B80 symmetric80 tags80_2 footprints80_2 labels80_2]
  exact value49_80

theorem checked51_80 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x34873) = (-378218023342934118671797747200) := by
  rw [← matrix80, ← score_eq51 B80 symmetric80 tags80_2 footprints80_2 labels80_2]
  exact value51_80

end Erdos23Certificate89H7Small
