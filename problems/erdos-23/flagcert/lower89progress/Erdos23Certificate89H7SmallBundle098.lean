import Erdos23Certificate89H7SmallNumeric098
import Erdos23Certificate89H7SmallNumeric099
import Erdos23Certificate89H7SmallNumeric100
import Erdos23Certificate89H7SmallNumeric101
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

private theorem matrix98 : B98 = Erdos23Enumeration.matrix 7 0x25b3 := core_matrix 7 0x25b3
private theorem symmetric98 : Symmetric B98 := by
  change ∀ a b : Fin 7, B98 a b = B98 b a
  decide +kernel

private theorem footprints98_2 : checkFootprintTags B98 2 tags98_2 = true := by decide +kernel
private theorem labels98_2 : checkTagLabels models2 tags98_2 = true := by decide +kernel

private theorem footprints98_3 : checkFootprintTags B98 3 tags98_3 = true := by decide +kernel
private theorem labels98_3 : checkTagLabels models3 tags98_3 = true := by decide +kernel

theorem checked29_98 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x25b3) = (5265521354567357936981913600) := by
  rw [← matrix98, ← score_eq29 B98 symmetric98 tags98_3 footprints98_3 labels98_3]
  exact value29_98

theorem checked37_98 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x25b3) = (-9087362347661288420909726131200) := by
  rw [← matrix98, ← score_eq37 B98 symmetric98 tags98_3 footprints98_3 labels98_3]
  exact value37_98

theorem checked48_98 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x25b3) = (-1479434274004193428448169350400) := by
  rw [← matrix98, ← score_eq48 B98 symmetric98 tags98_3 footprints98_3 labels98_3]
  exact value48_98

theorem checked49_98 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x25b3) = (-1787116005371951967734594496000) := by
  rw [← matrix98, ← score_eq49 B98 symmetric98 tags98_2 footprints98_2 labels98_2]
  exact value49_98

theorem checked51_98 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x25b3) = (552600976751182323787430361600) := by
  rw [← matrix98, ← score_eq51 B98 symmetric98 tags98_2 footprints98_2 labels98_2]
  exact value51_98

private theorem matrix99 : B99 = Erdos23Enumeration.matrix 7 0xa5b3 := core_matrix 7 0xa5b3
private theorem symmetric99 : Symmetric B99 := by
  change ∀ a b : Fin 7, B99 a b = B99 b a
  decide +kernel

private theorem footprints99_2 : checkFootprintTags B99 2 tags99_2 = true := by decide +kernel
private theorem labels99_2 : checkTagLabels models2 tags99_2 = true := by decide +kernel

private theorem footprints99_3 : checkFootprintTags B99 3 tags99_3 = true := by decide +kernel
private theorem labels99_3 : checkTagLabels models3 tags99_3 = true := by decide +kernel

theorem checked29_99 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xa5b3) = (-137734713779324179448722176000) := by
  rw [← matrix99, ← score_eq29 B99 symmetric99 tags99_3 footprints99_3 labels99_3]
  exact value29_99

theorem checked37_99 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xa5b3) = (-724432900469507752357677427200) := by
  rw [← matrix99, ← score_eq37 B99 symmetric99 tags99_3 footprints99_3 labels99_3]
  exact value37_99

theorem checked48_99 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xa5b3) = (-565426662380099880269596579200) := by
  rw [← matrix99, ← score_eq48 B99 symmetric99 tags99_3 footprints99_3 labels99_3]
  exact value48_99

theorem checked49_99 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xa5b3) = (330790495691041098444336528000) := by
  rw [← matrix99, ← score_eq49 B99 symmetric99 tags99_2 footprints99_2 labels99_2]
  exact value49_99

theorem checked51_99 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xa5b3) = (-423388394865327759225256483200) := by
  rw [← matrix99, ← score_eq51 B99 symmetric99 tags99_2 footprints99_2 labels99_2]
  exact value51_99

private theorem matrix100 : B100 = Erdos23Enumeration.matrix 7 0x825b3 := core_matrix 7 0x825b3
private theorem symmetric100 : Symmetric B100 := by
  change ∀ a b : Fin 7, B100 a b = B100 b a
  decide +kernel

private theorem footprints100_2 : checkFootprintTags B100 2 tags100_2 = true := by decide +kernel
private theorem labels100_2 : checkTagLabels models2 tags100_2 = true := by decide +kernel

private theorem footprints100_3 : checkFootprintTags B100 3 tags100_3 = true := by decide +kernel
private theorem labels100_3 : checkTagLabels models3 tags100_3 = true := by decide +kernel

theorem checked29_100 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x825b3) = (1464247592174394871825318444800) := by
  rw [← matrix100, ← score_eq29 B100 symmetric100 tags100_3 footprints100_3 labels100_3]
  exact value29_100

theorem checked37_100 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x825b3) = (3209543813310758417092282992000) := by
  rw [← matrix100, ← score_eq37 B100 symmetric100 tags100_3 footprints100_3 labels100_3]
  exact value37_100

theorem checked48_100 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x825b3) = (-6755722766946630837179342476800) := by
  rw [← matrix100, ← score_eq48 B100 symmetric100 tags100_3 footprints100_3 labels100_3]
  exact value48_100

theorem checked49_100 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x825b3) = (-1073084742176571781175700720000) := by
  rw [← matrix100, ← score_eq49 B100 symmetric100 tags100_2 footprints100_2 labels100_2]
  exact value49_100

theorem checked51_100 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x825b3) = (1020389781662197358034501648000) := by
  rw [← matrix100, ← score_eq51 B100 symmetric100 tags100_2 footprints100_2 labels100_2]
  exact value51_100

private theorem matrix101 : B101 = Erdos23Enumeration.matrix 7 0x8a5b3 := core_matrix 7 0x8a5b3
private theorem symmetric101 : Symmetric B101 := by
  change ∀ a b : Fin 7, B101 a b = B101 b a
  decide +kernel

private theorem footprints101_2 : checkFootprintTags B101 2 tags101_2 = true := by decide +kernel
private theorem labels101_2 : checkTagLabels models2 tags101_2 = true := by decide +kernel

private theorem footprints101_3 : checkFootprintTags B101 3 tags101_3 = true := by decide +kernel
private theorem labels101_3 : checkTagLabels models3 tags101_3 = true := by decide +kernel

theorem checked29_101 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8a5b3) = (211653619310173728672248140800) := by
  rw [← matrix101, ← score_eq29 B101 symmetric101 tags101_3 footprints101_3 labels101_3]
  exact value29_101

theorem checked37_101 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8a5b3) = (-1466919874599115893944248800000) := by
  rw [← matrix101, ← score_eq37 B101 symmetric101 tags101_3 footprints101_3 labels101_3]
  exact value37_101

theorem checked48_101 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8a5b3) = (1364520802503728593689642230400) := by
  rw [← matrix101, ← score_eq48 B101 symmetric101 tags101_3 footprints101_3 labels101_3]
  exact value48_101

theorem checked49_101 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8a5b3) = (-2308464093144152828934824544000) := by
  rw [← matrix101, ← score_eq49 B101 symmetric101 tags101_2 footprints101_2 labels101_2]
  exact value49_101

theorem checked51_101 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8a5b3) = (-93430221166540616232055104000) := by
  rw [← matrix101, ← score_eq51 B101 symmetric101 tags101_2 footprints101_2 labels101_2]
  exact value51_101

end Erdos23Certificate89H7Small
