import Erdos23Certificate89H7SmallNumeric047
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

private theorem matrix47 : B47 = Erdos23Enumeration.matrix 7 0x40713 := core_matrix 7 0x40713
private theorem symmetric47 : Symmetric B47 := by
  change ∀ a b : Fin 7, B47 a b = B47 b a
  decide +kernel

private theorem footprints47_2 : checkFootprintTags B47 2 tags47_2 = true := by decide +kernel
private theorem labels47_2 : checkTagLabels models2 tags47_2 = true := by decide +kernel

private theorem footprints47_3 : checkFootprintTags B47 3 tags47_3 = true := by decide +kernel
private theorem labels47_3 : checkTagLabels models3 tags47_3 = true := by decide +kernel

theorem checked29_47 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x40713) = (325178718279523299371892096000) := by
  rw [← matrix47, ← score_eq29 B47 symmetric47 tags47_3 footprints47_3 labels47_3]
  exact value29_47

theorem checked37_47 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x40713) = (-4220897224597142739457158489600) := by
  rw [← matrix47, ← score_eq37 B47 symmetric47 tags47_3 footprints47_3 labels47_3]
  exact value37_47

theorem checked48_47 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x40713) = (2011281538740326196841109289600) := by
  rw [← matrix47, ← score_eq48 B47 symmetric47 tags47_3 footprints47_3 labels47_3]
  exact value48_47

theorem checked49_47 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x40713) = (304404569030087604391176864000) := by
  rw [← matrix47, ← score_eq49 B47 symmetric47 tags47_2 footprints47_2 labels47_2]
  exact value49_47

theorem checked51_47 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x40713) = (333246150434043309953282284800) := by
  rw [← matrix47, ← score_eq51 B47 symmetric47 tags47_2 footprints47_2 labels47_2]
  exact value51_47

end Erdos23Certificate89H7Small
