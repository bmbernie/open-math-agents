import Erdos23Certificate89H7SmallNumeric005
import Erdos23Certificate89H7SmallNumeric006
import Erdos23Certificate89H7SmallNumeric007
import Erdos23Certificate89H7SmallNumeric009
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

private theorem matrix5 : B5 = Erdos23Enumeration.matrix 7 0x61 := core_matrix 7 0x61
private theorem symmetric5 : Symmetric B5 := by
  change ∀ a b : Fin 7, B5 a b = B5 b a
  decide +kernel

private theorem footprints5_2 : checkFootprintTags B5 2 tags5_2 = true := by decide +kernel
private theorem labels5_2 : checkTagLabels models2 tags5_2 = true := by decide +kernel

private theorem footprints5_3 : checkFootprintTags B5 3 tags5_3 = true := by decide +kernel
private theorem labels5_3 : checkTagLabels models3 tags5_3 = true := by decide +kernel

theorem checked29_5 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x61) = (0) := by
  rw [← matrix5, ← score_eq29 B5 symmetric5 tags5_3 footprints5_3 labels5_3]
  exact value29_5

theorem checked37_5 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x61) = (-3217811773808517930682765142400) := by
  rw [← matrix5, ← score_eq37 B5 symmetric5 tags5_3 footprints5_3 labels5_3]
  exact value37_5

theorem checked48_5 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x61) = (1563297754504225820479117488000) := by
  rw [← matrix5, ← score_eq48 B5 symmetric5 tags5_3 footprints5_3 labels5_3]
  exact value48_5

theorem checked49_5 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x61) = (-84667910242920151222684224000) := by
  rw [← matrix5, ← score_eq49 B5 symmetric5 tags5_2 footprints5_2 labels5_2]
  exact value49_5

theorem checked51_5 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x61) = (42217599113047761019129497600) := by
  rw [← matrix5, ← score_eq51 B5 symmetric5 tags5_2 footprints5_2 labels5_2]
  exact value51_5

private theorem matrix6 : B6 = Erdos23Enumeration.matrix 7 0x461 := core_matrix 7 0x461
private theorem symmetric6 : Symmetric B6 := by
  change ∀ a b : Fin 7, B6 a b = B6 b a
  decide +kernel

private theorem footprints6_2 : checkFootprintTags B6 2 tags6_2 = true := by decide +kernel
private theorem labels6_2 : checkTagLabels models2 tags6_2 = true := by decide +kernel

private theorem footprints6_3 : checkFootprintTags B6 3 tags6_3 = true := by decide +kernel
private theorem labels6_3 : checkTagLabels models3 tags6_3 = true := by decide +kernel

theorem checked29_6 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x461) = (0) := by
  rw [← matrix6, ← score_eq29 B6 symmetric6 tags6_3 footprints6_3 labels6_3]
  exact value29_6

theorem checked37_6 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x461) = (-2242423248518656911665606140800) := by
  rw [← matrix6, ← score_eq37 B6 symmetric6 tags6_3 footprints6_3 labels6_3]
  exact value37_6

theorem checked48_6 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x461) = (-1521012422126826674560867968000) := by
  rw [← matrix6, ← score_eq48 B6 symmetric6 tags6_3 footprints6_3 labels6_3]
  exact value48_6

theorem checked49_6 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x461) = (-1243148855943151901112648048000) := by
  rw [← matrix6, ← score_eq49 B6 symmetric6 tags6_2 footprints6_2 labels6_2]
  exact value49_6

theorem checked51_6 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x461) = (593941605027620507492436201600) := by
  rw [← matrix6, ← score_eq51 B6 symmetric6 tags6_2 footprints6_2 labels6_2]
  exact value51_6

private theorem matrix7 : B7 = Erdos23Enumeration.matrix 7 0x8461 := core_matrix 7 0x8461
private theorem symmetric7 : Symmetric B7 := by
  change ∀ a b : Fin 7, B7 a b = B7 b a
  decide +kernel

private theorem footprints7_2 : checkFootprintTags B7 2 tags7_2 = true := by decide +kernel
private theorem labels7_2 : checkTagLabels models2 tags7_2 = true := by decide +kernel

private theorem footprints7_3 : checkFootprintTags B7 3 tags7_3 = true := by decide +kernel
private theorem labels7_3 : checkTagLabels models3 tags7_3 = true := by decide +kernel

theorem checked29_7 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8461) = (0) := by
  rw [← matrix7, ← score_eq29 B7 symmetric7 tags7_3 footprints7_3 labels7_3]
  exact value29_7

theorem checked37_7 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8461) = (-7505315786737748673951537772800) := by
  rw [← matrix7, ← score_eq37 B7 symmetric7 tags7_3 footprints7_3 labels7_3]
  exact value37_7

theorem checked48_7 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8461) = (596177604202541018330924697600) := by
  rw [← matrix7, ← score_eq48 B7 symmetric7 tags7_3 footprints7_3 labels7_3]
  exact value48_7

theorem checked49_7 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8461) = (1577621967403946300756555328000) := by
  rw [← matrix7, ← score_eq49 B7 symmetric7 tags7_2 footprints7_2 labels7_2]
  exact value49_7

theorem checked51_7 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8461) = (-655079890506289383500856691200) := by
  rw [← matrix7, ← score_eq51 B7 symmetric7 tags7_2 footprints7_2 labels7_2]
  exact value51_7

private theorem matrix9 : B9 = Erdos23Enumeration.matrix 7 0x20461 := core_matrix 7 0x20461
private theorem symmetric9 : Symmetric B9 := by
  change ∀ a b : Fin 7, B9 a b = B9 b a
  decide +kernel

private theorem footprints9_2 : checkFootprintTags B9 2 tags9_2 = true := by decide +kernel
private theorem labels9_2 : checkTagLabels models2 tags9_2 = true := by decide +kernel

private theorem footprints9_3 : checkFootprintTags B9 3 tags9_3 = true := by decide +kernel
private theorem labels9_3 : checkTagLabels models3 tags9_3 = true := by decide +kernel

theorem checked29_9 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x20461) = (0) := by
  rw [← matrix9, ← score_eq29 B9 symmetric9 tags9_3 footprints9_3 labels9_3]
  exact value29_9

theorem checked37_9 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x20461) = (-5194532214315857096198499600000) := by
  rw [← matrix9, ← score_eq37 B9 symmetric9 tags9_3 footprints9_3 labels9_3]
  exact value37_9

theorem checked48_9 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x20461) = (-4468174179478890681600902995200) := by
  rw [← matrix9, ← score_eq48 B9 symmetric9 tags9_3 footprints9_3 labels9_3]
  exact value48_9

theorem checked49_9 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x20461) = (-1361924371234364875050904560000) := by
  rw [← matrix9, ← score_eq49 B9 symmetric9 tags9_2 footprints9_2 labels9_2]
  exact value49_9

theorem checked51_9 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x20461) = (636159204140668268511565699200) := by
  rw [← matrix9, ← score_eq51 B9 symmetric9 tags9_2 footprints9_2 labels9_2]
  exact value51_9

end Erdos23Certificate89H7Small
