import Erdos23Certificate89H7SmallNumeric102
import Erdos23Certificate89H7SmallNumeric103
import Erdos23Certificate89H7SmallNumeric104
import Erdos23Certificate89H7SmallNumeric105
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

private theorem matrix102 : B102 = Erdos23Enumeration.matrix 7 0x1825b3 := core_matrix 7 0x1825b3
private theorem symmetric102 : Symmetric B102 := by
  change ∀ a b : Fin 7, B102 a b = B102 b a
  decide +kernel

private theorem footprints102_2 : checkFootprintTags B102 2 tags102_2 = true := by decide +kernel
private theorem labels102_2 : checkTagLabels models2 tags102_2 = true := by decide +kernel

private theorem footprints102_3 : checkFootprintTags B102 3 tags102_3 = true := by decide +kernel
private theorem labels102_3 : checkTagLabels models3 tags102_3 = true := by decide +kernel

theorem checked29_102 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1825b3) = (4549038942958049379227506272000) := by
  rw [← matrix102, ← score_eq29 B102 symmetric102 tags102_3 footprints102_3 labels102_3]
  exact value29_102

theorem checked37_102 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1825b3) = (6562402952826984099224430873600) := by
  rw [← matrix102, ← score_eq37 B102 symmetric102 tags102_3 footprints102_3 labels102_3]
  exact value37_102

theorem checked48_102 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1825b3) = (-3848420656268635862244402988800) := by
  rw [← matrix102, ← score_eq48 B102 symmetric102 tags102_3 footprints102_3 labels102_3]
  exact value48_102

theorem checked49_102 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1825b3) = (-174828737595754058356086624000) := by
  rw [← matrix102, ← score_eq49 B102 symmetric102 tags102_2 footprints102_2 labels102_2]
  exact value49_102

theorem checked51_102 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1825b3) = (1073287398758276665371051705600) := by
  rw [← matrix102, ← score_eq51 B102 symmetric102 tags102_2 footprints102_2 labels102_2]
  exact value51_102

private theorem matrix103 : B103 = Erdos23Enumeration.matrix 7 0x65b3 := core_matrix 7 0x65b3
private theorem symmetric103 : Symmetric B103 := by
  change ∀ a b : Fin 7, B103 a b = B103 b a
  decide +kernel

private theorem footprints103_2 : checkFootprintTags B103 2 tags103_2 = true := by decide +kernel
private theorem labels103_2 : checkTagLabels models2 tags103_2 = true := by decide +kernel

private theorem footprints103_3 : checkFootprintTags B103 3 tags103_3 = true := by decide +kernel
private theorem labels103_3 : checkTagLabels models3 tags103_3 = true := by decide +kernel

theorem checked29_103 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x65b3) = (0) := by
  rw [← matrix103, ← score_eq29 B103 symmetric103 tags103_3 footprints103_3 labels103_3]
  exact value29_103

theorem checked37_103 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x65b3) = (-10141016633649410391290757888000) := by
  rw [← matrix103, ← score_eq37 B103 symmetric103 tags103_3 footprints103_3 labels103_3]
  exact value37_103

theorem checked48_103 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x65b3) = (-4811819358461279848528184524800) := by
  rw [← matrix103, ← score_eq48 B103 symmetric103 tags103_3 footprints103_3 labels103_3]
  exact value48_103

theorem checked49_103 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x65b3) = (-3576598565862796396332490080000) := by
  rw [← matrix103, ← score_eq49 B103 symmetric103 tags103_2 footprints103_2 labels103_2]
  exact value49_103

theorem checked51_103 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x65b3) = (941098924376520069399921158400) := by
  rw [← matrix103, ← score_eq51 B103 symmetric103 tags103_2 footprints103_2 labels103_2]
  exact value51_103

private theorem matrix104 : B104 = Erdos23Enumeration.matrix 7 0xe5b3 := core_matrix 7 0xe5b3
private theorem symmetric104 : Symmetric B104 := by
  change ∀ a b : Fin 7, B104 a b = B104 b a
  decide +kernel

private theorem footprints104_2 : checkFootprintTags B104 2 tags104_2 = true := by decide +kernel
private theorem labels104_2 : checkTagLabels models2 tags104_2 = true := by decide +kernel

private theorem footprints104_3 : checkFootprintTags B104 3 tags104_3 = true := by decide +kernel
private theorem labels104_3 : checkTagLabels models3 tags104_3 = true := by decide +kernel

theorem checked29_104 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xe5b3) = (1158258700575902600690082883200) := by
  rw [← matrix104, ← score_eq29 B104 symmetric104 tags104_3 footprints104_3 labels104_3]
  exact value29_104

theorem checked37_104 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xe5b3) = (2981112539717052325916441510400) := by
  rw [← matrix104, ← score_eq37 B104 symmetric104 tags104_3 footprints104_3 labels104_3]
  exact value37_104

theorem checked48_104 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xe5b3) = (-2018895468813852943004666236800) := by
  rw [← matrix104, ← score_eq48 B104 symmetric104 tags104_3 footprints104_3 labels104_3]
  exact value48_104

theorem checked49_104 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xe5b3) = (99058025021078044694125584000) := by
  rw [← matrix104, ← score_eq49 B104 symmetric104 tags104_2 footprints104_2 labels104_2]
  exact value49_104

theorem checked51_104 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xe5b3) = (-323684232045443854372566979200) := by
  rw [← matrix104, ← score_eq51 B104 symmetric104 tags104_2 footprints104_2 labels104_2]
  exact value51_104

private theorem matrix105 : B105 = Erdos23Enumeration.matrix 7 0x365b3 := core_matrix 7 0x365b3
private theorem symmetric105 : Symmetric B105 := by
  change ∀ a b : Fin 7, B105 a b = B105 b a
  decide +kernel

private theorem footprints105_2 : checkFootprintTags B105 2 tags105_2 = true := by decide +kernel
private theorem labels105_2 : checkTagLabels models2 tags105_2 = true := by decide +kernel

private theorem footprints105_3 : checkFootprintTags B105 3 tags105_3 = true := by decide +kernel
private theorem labels105_3 : checkTagLabels models3 tags105_3 = true := by decide +kernel

theorem checked29_105 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x365b3) = (93181657806644425324323494400) := by
  rw [← matrix105, ← score_eq29 B105 symmetric105 tags105_3 footprints105_3 labels105_3]
  exact value29_105

theorem checked37_105 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x365b3) = (-395310602731213417378328352000) := by
  rw [← matrix105, ← score_eq37 B105 symmetric105 tags105_3 footprints105_3 labels105_3]
  exact value37_105

theorem checked48_105 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x365b3) = (1014728595214238917139306995200) := by
  rw [← matrix105, ← score_eq48 B105 symmetric105 tags105_3 footprints105_3 labels105_3]
  exact value48_105

theorem checked49_105 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x365b3) = (-994777713074949218611301952000) := by
  rw [← matrix105, ← score_eq49 B105 symmetric105 tags105_2 footprints105_2 labels105_2]
  exact value49_105

theorem checked51_105 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x365b3) = (-1417278613917930056130281875200) := by
  rw [← matrix105, ← score_eq51 B105 symmetric105 tags105_2 footprints105_2 labels105_2]
  exact value51_105

end Erdos23Certificate89H7Small
