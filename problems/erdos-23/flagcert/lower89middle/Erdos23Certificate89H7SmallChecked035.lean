import Erdos23Certificate89H7SmallNumeric035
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

private theorem matrix35 : B35 = Erdos23Enumeration.matrix 7 0x2113 := core_matrix 7 0x2113
private theorem symmetric35 : Symmetric B35 := by
  change ∀ a b : Fin 7, B35 a b = B35 b a
  decide +kernel

private theorem footprints35_2 : checkFootprintTags B35 2 tags35_2 = true := by decide +kernel
private theorem labels35_2 : checkTagLabels models2 tags35_2 = true := by decide +kernel

private theorem footprints35_3 : checkFootprintTags B35 3 tags35_3 = true := by decide +kernel
private theorem labels35_3 : checkTagLabels models3 tags35_3 = true := by decide +kernel

theorem checked29_35 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x2113) = (133560412755661979098446758400) := by
  rw [← matrix35, ← score_eq29 B35 symmetric35 tags35_3 footprints35_3 labels35_3]
  exact value29_35

theorem checked37_35 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x2113) = (797613613920120477024525657600) := by
  rw [← matrix35, ← score_eq37 B35 symmetric35 tags35_3 footprints35_3 labels35_3]
  exact value37_35

theorem checked48_35 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x2113) = (-303947401700680831595448038400) := by
  rw [← matrix35, ← score_eq48 B35 symmetric35 tags35_3 footprints35_3 labels35_3]
  exact value48_35

theorem checked49_35 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x2113) = (718563999632457588938808480000) := by
  rw [← matrix35, ← score_eq49 B35 symmetric35 tags35_2 footprints35_2 labels35_2]
  exact value49_35

theorem checked51_35 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x2113) = (-570487344476278294873378771200) := by
  rw [← matrix35, ← score_eq51 B35 symmetric35 tags35_2 footprints35_2 labels35_2]
  exact value51_35

end Erdos23Certificate89H7Small
