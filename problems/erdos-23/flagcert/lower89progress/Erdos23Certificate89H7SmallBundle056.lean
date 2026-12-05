import Erdos23Certificate89H7SmallNumeric056
import Erdos23Certificate89H7SmallNumeric057
import Erdos23Certificate89H7SmallNumeric058
import Erdos23Certificate89H7SmallNumeric059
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

private theorem matrix56 : B56 = Erdos23Enumeration.matrix 7 0x61b13 := core_matrix 7 0x61b13
private theorem symmetric56 : Symmetric B56 := by
  change ∀ a b : Fin 7, B56 a b = B56 b a
  decide +kernel

private theorem footprints56_2 : checkFootprintTags B56 2 tags56_2 = true := by decide +kernel
private theorem labels56_2 : checkTagLabels models2 tags56_2 = true := by decide +kernel

private theorem footprints56_3 : checkFootprintTags B56 3 tags56_3 = true := by decide +kernel
private theorem labels56_3 : checkTagLabels models3 tags56_3 = true := by decide +kernel

theorem checked29_56 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x61b13) = (-3097934317877912358790075084800) := by
  rw [← matrix56, ← score_eq29 B56 symmetric56 tags56_3 footprints56_3 labels56_3]
  exact value29_56

theorem checked37_56 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x61b13) = (-119243680173731466272969280000) := by
  rw [← matrix56, ← score_eq37 B56 symmetric56 tags56_3 footprints56_3 labels56_3]
  exact value37_56

theorem checked48_56 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x61b13) = (3577811529709473056335634745600) := by
  rw [← matrix56, ← score_eq48 B56 symmetric56 tags56_3 footprints56_3 labels56_3]
  exact value48_56

theorem checked49_56 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x61b13) = (171861165905397682379228640000) := by
  rw [← matrix56, ← score_eq49 B56 symmetric56 tags56_2 footprints56_2 labels56_2]
  exact value49_56

theorem checked51_56 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x61b13) = (273322207423214613661141267200) := by
  rw [← matrix56, ← score_eq51 B56 symmetric56 tags56_2 footprints56_2 labels56_2]
  exact value51_56

private theorem matrix57 : B57 = Erdos23Enumeration.matrix 7 0x109b13 := core_matrix 7 0x109b13
private theorem symmetric57 : Symmetric B57 := by
  change ∀ a b : Fin 7, B57 a b = B57 b a
  decide +kernel

private theorem footprints57_2 : checkFootprintTags B57 2 tags57_2 = true := by decide +kernel
private theorem labels57_2 : checkTagLabels models2 tags57_2 = true := by decide +kernel

private theorem footprints57_3 : checkFootprintTags B57 3 tags57_3 = true := by decide +kernel
private theorem labels57_3 : checkTagLabels models3 tags57_3 = true := by decide +kernel

theorem checked29_57 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x109b13) = (3153308805417567592954602259200) := by
  rw [← matrix57, ← score_eq29 B57 symmetric57 tags57_3 footprints57_3 labels57_3]
  exact value29_57

theorem checked37_57 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x109b13) = (7944594998958788329095532041600) := by
  rw [← matrix57, ← score_eq37 B57 symmetric57 tags57_3 footprints57_3 labels57_3]
  exact value37_57

theorem checked48_57 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x109b13) = (-3985935695516903264661500236800) := by
  rw [← matrix57, ← score_eq48 B57 symmetric57 tags57_3 footprints57_3 labels57_3]
  exact value48_57

theorem checked49_57 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x109b13) = (742293835671138457671717984000) := by
  rw [← matrix57, ← score_eq49 B57 symmetric57 tags57_2 footprints57_2 labels57_2]
  exact value49_57

theorem checked51_57 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x109b13) = (384977958134167689127638278400) := by
  rw [← matrix57, ← score_eq51 B57 symmetric57 tags57_2 footprints57_2 labels57_2]
  exact value51_57

private theorem matrix58 : B58 = Erdos23Enumeration.matrix 7 0x33 := core_matrix 7 0x33
private theorem symmetric58 : Symmetric B58 := by
  change ∀ a b : Fin 7, B58 a b = B58 b a
  decide +kernel

private theorem footprints58_2 : checkFootprintTags B58 2 tags58_2 = true := by decide +kernel
private theorem labels58_2 : checkTagLabels models2 tags58_2 = true := by decide +kernel

private theorem footprints58_3 : checkFootprintTags B58 3 tags58_3 = true := by decide +kernel
private theorem labels58_3 : checkTagLabels models3 tags58_3 = true := by decide +kernel

theorem checked29_58 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x33) = (0) := by
  rw [← matrix58, ← score_eq29 B58 symmetric58 tags58_3 footprints58_3 labels58_3]
  exact value29_58

theorem checked37_58 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x33) = (6905517407047272017059842124800) := by
  rw [← matrix58, ← score_eq37 B58 symmetric58 tags58_3 footprints58_3 labels58_3]
  exact value37_58

theorem checked48_58 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x33) = (4632489243488393417898321523200) := by
  rw [← matrix58, ← score_eq48 B58 symmetric58 tags58_3 footprints58_3 labels58_3]
  exact value48_58

theorem checked49_58 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x33) = (1997230385063814295677403968000) := by
  rw [← matrix58, ← score_eq49 B58 symmetric58 tags58_2 footprints58_2 labels58_2]
  exact value49_58

theorem checked51_58 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x33) = (-759916784034859698344330956800) := by
  rw [← matrix58, ← score_eq51 B58 symmetric58 tags58_2 footprints58_2 labels58_2]
  exact value51_58

private theorem matrix59 : B59 = Erdos23Enumeration.matrix 7 0x4033 := core_matrix 7 0x4033
private theorem symmetric59 : Symmetric B59 := by
  change ∀ a b : Fin 7, B59 a b = B59 b a
  decide +kernel

private theorem footprints59_2 : checkFootprintTags B59 2 tags59_2 = true := by decide +kernel
private theorem labels59_2 : checkTagLabels models2 tags59_2 = true := by decide +kernel

private theorem footprints59_3 : checkFootprintTags B59 3 tags59_3 = true := by decide +kernel
private theorem labels59_3 : checkTagLabels models3 tags59_3 = true := by decide +kernel

theorem checked29_59 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x4033) = (0) := by
  rw [← matrix59, ← score_eq29 B59 symmetric59 tags59_3 footprints59_3 labels59_3]
  exact value29_59

theorem checked37_59 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x4033) = (-9342309275915488602419484748800) := by
  rw [← matrix59, ← score_eq37 B59 symmetric59 tags59_3 footprints59_3 labels59_3]
  exact value37_59

theorem checked48_59 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x4033) = (-367324058179377778803352089600) := by
  rw [← matrix59, ← score_eq48 B59 symmetric59 tags59_3 footprints59_3 labels59_3]
  exact value48_59

theorem checked49_59 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x4033) = (1468612603830248406624080448000) := by
  rw [← matrix59, ← score_eq49 B59 symmetric59 tags59_2 footprints59_2 labels59_2]
  exact value49_59

theorem checked51_59 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x4033) = (-759916784034859698344330956800) := by
  rw [← matrix59, ← score_eq51 B59 symmetric59 tags59_2 footprints59_2 labels59_2]
  exact value51_59

end Erdos23Certificate89H7Small
