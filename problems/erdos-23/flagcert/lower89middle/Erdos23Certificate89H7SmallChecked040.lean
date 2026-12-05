import Erdos23Certificate89H7SmallNumeric040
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

private theorem matrix40 : B40 = Erdos23Enumeration.matrix 7 0x36113 := core_matrix 7 0x36113
private theorem symmetric40 : Symmetric B40 := by
  change ∀ a b : Fin 7, B40 a b = B40 b a
  decide +kernel

private theorem footprints40_2 : checkFootprintTags B40 2 tags40_2 = true := by decide +kernel
private theorem labels40_2 : checkTagLabels models2 tags40_2 = true := by decide +kernel

private theorem footprints40_3 : checkFootprintTags B40 3 tags40_3 = true := by decide +kernel
private theorem labels40_3 : checkTagLabels models3 tags40_3 = true := by decide +kernel

theorem checked29_40 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x36113) = (-3040474650690317340936970195200) := by
  rw [← matrix40, ← score_eq29 B40 symmetric40 tags40_3 footprints40_3 labels40_3]
  exact value29_40

theorem checked37_40 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x36113) = (-2309008498728996769375685414400) := by
  rw [← matrix40, ← score_eq37 B40 symmetric40 tags40_3 footprints40_3 labels40_3]
  exact value37_40

theorem checked48_40 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x36113) = (4347805592026724346021110361600) := by
  rw [← matrix40, ← score_eq48 B40 symmetric40 tags40_3 footprints40_3 labels40_3]
  exact value48_40

theorem checked49_40 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x36113) = (-2589400860414129249441972480000) := by
  rw [← matrix40, ← score_eq49 B40 symmetric40 tags40_2 footprints40_2 labels40_2]
  exact value49_40

theorem checked51_40 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x36113) = (-269302831454893045320106041600) := by
  rw [← matrix40, ← score_eq51 B40 symmetric40 tags40_2 footprints40_2 labels40_2]
  exact value51_40

end Erdos23Certificate89H7Small
