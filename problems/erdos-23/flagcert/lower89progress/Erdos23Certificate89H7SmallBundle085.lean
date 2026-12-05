import Erdos23Certificate89H7SmallNumeric085
import Erdos23Certificate89H7SmallNumeric089
import Erdos23Certificate89H7SmallNumeric090
import Erdos23Certificate89H7SmallNumeric093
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

private theorem matrix85 : B85 = Erdos23Enumeration.matrix 7 0x85b3 := core_matrix 7 0x85b3
private theorem symmetric85 : Symmetric B85 := by
  change ∀ a b : Fin 7, B85 a b = B85 b a
  decide +kernel

private theorem footprints85_2 : checkFootprintTags B85 2 tags85_2 = true := by decide +kernel
private theorem labels85_2 : checkTagLabels models2 tags85_2 = true := by decide +kernel

private theorem footprints85_3 : checkFootprintTags B85 3 tags85_3 = true := by decide +kernel
private theorem labels85_3 : checkTagLabels models3 tags85_3 = true := by decide +kernel

theorem checked29_85 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x85b3) = (-884657665771498108819840896000) := by
  rw [← matrix85, ← score_eq29 B85 symmetric85 tags85_3 footprints85_3 labels85_3]
  exact value29_85

theorem checked37_85 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x85b3) = (-2071924162632388478108785305600) := by
  rw [← matrix85, ← score_eq37 B85 symmetric85 tags85_3 footprints85_3 labels85_3]
  exact value37_85

theorem checked48_85 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x85b3) = (-1682682179900800688691785827200) := by
  rw [← matrix85, ← score_eq48 B85 symmetric85 tags85_3 footprints85_3 labels85_3]
  exact value48_85

theorem checked49_85 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x85b3) = (812223301269081857431842720000) := by
  rw [← matrix85, ← score_eq49 B85 symmetric85 tags85_2 footprints85_2 labels85_2]
  exact value49_85

theorem checked51_85 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x85b3) = (-750348322778144463937728595200) := by
  rw [← matrix85, ← score_eq51 B85 symmetric85 tags85_2 footprints85_2 labels85_2]
  exact value51_85

private theorem matrix89 : B89 = Erdos23Enumeration.matrix 7 0x9b3 := core_matrix 7 0x9b3
private theorem symmetric89 : Symmetric B89 := by
  change ∀ a b : Fin 7, B89 a b = B89 b a
  decide +kernel

private theorem footprints89_2 : checkFootprintTags B89 2 tags89_2 = true := by decide +kernel
private theorem labels89_2 : checkTagLabels models2 tags89_2 = true := by decide +kernel

private theorem footprints89_3 : checkFootprintTags B89 3 tags89_3 = true := by decide +kernel
private theorem labels89_3 : checkTagLabels models3 tags89_3 = true := by decide +kernel

theorem checked29_89 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x9b3) = (162049172027598700494941491200) := by
  rw [← matrix89, ← score_eq29 B89 symmetric89 tags89_3 footprints89_3 labels89_3]
  exact value29_89

theorem checked37_89 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x9b3) = (3412625008005606236182952659200) := by
  rw [← matrix89, ← score_eq37 B89 symmetric89 tags89_3 footprints89_3 labels89_3]
  exact value37_89

theorem checked48_89 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x9b3) = (-907443906822162795977832124800) := by
  rw [← matrix89, ← score_eq48 B89 symmetric89 tags89_3 footprints89_3 labels89_3]
  exact value48_89

theorem checked49_89 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x9b3) = (392903245051801021719841968000) := by
  rw [← matrix89, ← score_eq49 B89 symmetric89 tags89_2 footprints89_2 labels89_2]
  exact value49_89

theorem checked51_89 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x9b3) = (-64936648337304751222516963200) := by
  rw [← matrix89, ← score_eq51 B89 symmetric89 tags89_2 footprints89_2 labels89_2]
  exact value51_89

private theorem matrix90 : B90 = Erdos23Enumeration.matrix 7 0x109b3 := core_matrix 7 0x109b3
private theorem symmetric90 : Symmetric B90 := by
  change ∀ a b : Fin 7, B90 a b = B90 b a
  decide +kernel

private theorem footprints90_2 : checkFootprintTags B90 2 tags90_2 = true := by decide +kernel
private theorem labels90_2 : checkTagLabels models2 tags90_2 = true := by decide +kernel

private theorem footprints90_3 : checkFootprintTags B90 3 tags90_3 = true := by decide +kernel
private theorem labels90_3 : checkTagLabels models3 tags90_3 = true := by decide +kernel

theorem checked29_90 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x109b3) = (3747992304994639050309865027200) := by
  rw [← matrix90, ← score_eq29 B90 symmetric90 tags90_3 footprints90_3 labels90_3]
  exact value29_90

theorem checked37_90 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x109b3) = (7368535004822500937603881305600) := by
  rw [← matrix90, ← score_eq37 B90 symmetric90 tags90_3 footprints90_3 labels90_3]
  exact value37_90

theorem checked48_90 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x109b3) = (-2637316192550441470747199136000) := by
  rw [← matrix90, ← score_eq48 B90 symmetric90 tags90_3 footprints90_3 labels90_3]
  exact value48_90

theorem checked49_90 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x109b3) = (793893314825656194330753264000) := by
  rw [← matrix90, ← score_eq49 B90 symmetric90 tags90_2 footprints90_2 labels90_2]
  exact value49_90

theorem checked51_90 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x109b3) = (618427043216937577344841257600) := by
  rw [← matrix90, ← score_eq51 B90 symmetric90 tags90_2 footprints90_2 labels90_2]
  exact value51_90

private theorem matrix93 : B93 = Erdos23Enumeration.matrix 7 0x19b3 := core_matrix 7 0x19b3
private theorem symmetric93 : Symmetric B93 := by
  change ∀ a b : Fin 7, B93 a b = B93 b a
  decide +kernel

private theorem footprints93_2 : checkFootprintTags B93 2 tags93_2 = true := by decide +kernel
private theorem labels93_2 : checkTagLabels models2 tags93_2 = true := by decide +kernel

private theorem footprints93_3 : checkFootprintTags B93 3 tags93_3 = true := by decide +kernel
private theorem labels93_3 : checkTagLabels models3 tags93_3 = true := by decide +kernel

theorem checked29_93 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x19b3) = (0) := by
  rw [← matrix93, ← score_eq29 B93 symmetric93 tags93_3 footprints93_3 labels93_3]
  exact value29_93

theorem checked37_93 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x19b3) = (3296491428565717169833175961600) := by
  rw [← matrix93, ← score_eq37 B93 symmetric93 tags93_3 footprints93_3 labels93_3]
  exact value37_93

theorem checked48_93 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x19b3) = (3551946584906469264112244908800) := by
  rw [← matrix93, ← score_eq48 B93 symmetric93 tags93_3 footprints93_3 labels93_3]
  exact value48_93

theorem checked49_93 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x19b3) = (564274055756058848866334592000) := by
  rw [← matrix93, ← score_eq49 B93 symmetric93 tags93_2 footprints93_2 labels93_2]
  exact value49_93

theorem checked51_93 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x19b3) = (-5114044840744333478849356800) := by
  rw [← matrix93, ← score_eq51 B93 symmetric93 tags93_2 footprints93_2 labels93_2]
  exact value51_93

end Erdos23Certificate89H7Small
