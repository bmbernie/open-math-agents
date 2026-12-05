import Erdos23Certificate89H7SmallNumeric030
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

private theorem matrix30 : B30 = Erdos23Enumeration.matrix 7 0x408b := core_matrix 7 0x408b
private theorem symmetric30 : Symmetric B30 := by
  change ∀ a b : Fin 7, B30 a b = B30 b a
  decide +kernel

private theorem footprints30_2 : checkFootprintTags B30 2 tags30_2 = true := by decide +kernel
private theorem labels30_2 : checkTagLabels models2 tags30_2 = true := by decide +kernel

private theorem footprints30_3 : checkFootprintTags B30 3 tags30_3 = true := by decide +kernel
private theorem labels30_3 : checkTagLabels models3 tags30_3 = true := by decide +kernel

theorem checked29_30 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x408b) = (-278307989616621319567925328000) := by
  rw [← matrix30, ← score_eq29 B30 symmetric30 tags30_3 footprints30_3 labels30_3]
  exact value29_30

theorem checked37_30 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x408b) = (2345716412576554737306084220800) := by
  rw [← matrix30, ← score_eq37 B30 symmetric30 tags30_3 footprints30_3 labels30_3]
  exact value37_30

theorem checked48_30 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x408b) = (-1043315004664060203969594624000) := by
  rw [← matrix30, ← score_eq48 B30 symmetric30 tags30_3 footprints30_3 labels30_3]
  exact value48_30

theorem checked49_30 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x408b) = (34823295502153969517684208000) := by
  rw [← matrix30, ← score_eq49 B30 symmetric30 tags30_2 footprints30_2 labels30_2]
  exact value49_30

theorem checked51_30 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x408b) = (264572549519112237047236099200) := by
  rw [← matrix30, ← score_eq51 B30 symmetric30 tags30_2 footprints30_2 labels30_2]
  exact value51_30

end Erdos23Certificate89H7Small
