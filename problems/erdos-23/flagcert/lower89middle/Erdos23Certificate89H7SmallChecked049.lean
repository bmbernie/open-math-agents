import Erdos23Certificate89H7SmallNumeric049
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

private theorem matrix49 : B49 = Erdos23Enumeration.matrix 7 0x110713 := core_matrix 7 0x110713
private theorem symmetric49 : Symmetric B49 := by
  change ∀ a b : Fin 7, B49 a b = B49 b a
  decide +kernel

private theorem footprints49_2 : checkFootprintTags B49 2 tags49_2 = true := by decide +kernel
private theorem labels49_2 : checkTagLabels models2 tags49_2 = true := by decide +kernel

private theorem footprints49_3 : checkFootprintTags B49 3 tags49_3 = true := by decide +kernel
private theorem labels49_3 : checkTagLabels models3 tags49_3 = true := by decide +kernel

theorem checked29_49 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x110713) = (682506673156217943157978022400) := by
  rw [← matrix49, ← score_eq29 B49 symmetric49 tags49_3 footprints49_3 labels49_3]
  exact value29_49

theorem checked37_49 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x110713) = (7543656989636623095524107824000) := by
  rw [← matrix49, ← score_eq37 B49 symmetric49 tags49_3 footprints49_3 labels49_3]
  exact value37_49

theorem checked48_49 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x110713) = (246772469647638797528259686400) := by
  rw [← matrix49, ← score_eq48 B49 symmetric49 tags49_3 footprints49_3 labels49_3]
  exact value48_49

theorem checked49_49 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x110713) = (391365550227252111658386624000) := by
  rw [← matrix49, ← score_eq49 B49 symmetric49 tags49_2 footprints49_2 labels49_2]
  exact value49_49

theorem checked51_49 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x110713) = (-411630721048957355587888646400) := by
  rw [← matrix49, ← score_eq51 B49 symmetric49 tags49_2 footprints49_2 labels49_2]
  exact value51_49

end Erdos23Certificate89H7Small
