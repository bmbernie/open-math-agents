import Erdos23Certificate89H7SmallNumeric081
import Erdos23Certificate89H7SmallNumeric082
import Erdos23Certificate89H7SmallNumeric083
import Erdos23Certificate89H7SmallNumeric084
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

private theorem matrix81 : B81 = Erdos23Enumeration.matrix 7 0xa4873 := core_matrix 7 0xa4873
private theorem symmetric81 : Symmetric B81 := by
  change ∀ a b : Fin 7, B81 a b = B81 b a
  decide +kernel

private theorem footprints81_2 : checkFootprintTags B81 2 tags81_2 = true := by decide +kernel
private theorem labels81_2 : checkTagLabels models2 tags81_2 = true := by decide +kernel

private theorem footprints81_3 : checkFootprintTags B81 3 tags81_3 = true := by decide +kernel
private theorem labels81_3 : checkTagLabels models3 tags81_3 = true := by decide +kernel

theorem checked29_81 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xa4873) = (-60740399795202806975998732800) := by
  rw [← matrix81, ← score_eq29 B81 symmetric81 tags81_3 footprints81_3 labels81_3]
  exact value29_81

theorem checked37_81 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xa4873) = (-1020210272003388714250197888000) := by
  rw [← matrix81, ← score_eq37 B81 symmetric81 tags81_3 footprints81_3 labels81_3]
  exact value37_81

theorem checked48_81 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xa4873) = (-962971665010041111345772790400) := by
  rw [← matrix81, ← score_eq48 B81 symmetric81 tags81_3 footprints81_3 labels81_3]
  exact value48_81

theorem checked49_81 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xa4873) = (-3941059140207610830970567776000) := by
  rw [← matrix81, ← score_eq49 B81 symmetric81 tags81_2 footprints81_2 labels81_2]
  exact value49_81

theorem checked51_81 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xa4873) = (546690718492961894561192313600) := by
  rw [← matrix81, ← score_eq51 B81 symmetric81 tags81_2 footprints81_2 labels81_2]
  exact value51_81

private theorem matrix82 : B82 = Erdos23Enumeration.matrix 7 0x1b3 := core_matrix 7 0x1b3
private theorem symmetric82 : Symmetric B82 := by
  change ∀ a b : Fin 7, B82 a b = B82 b a
  decide +kernel

private theorem footprints82_2 : checkFootprintTags B82 2 tags82_2 = true := by decide +kernel
private theorem labels82_2 : checkTagLabels models2 tags82_2 = true := by decide +kernel

private theorem footprints82_3 : checkFootprintTags B82 3 tags82_3 = true := by decide +kernel
private theorem labels82_3 : checkTagLabels models3 tags82_3 = true := by decide +kernel

theorem checked29_82 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1b3) = (0) := by
  rw [← matrix82, ← score_eq29 B82 symmetric82 tags82_3 footprints82_3 labels82_3]
  exact value29_82

theorem checked37_82 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1b3) = (2054587987073113155675178675200) := by
  rw [← matrix82, ← score_eq37 B82 symmetric82 tags82_3 footprints82_3 labels82_3]
  exact value37_82

theorem checked48_82 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1b3) = (3284638598747553343417773590400) := by
  rw [← matrix82, ← score_eq48 B82 symmetric82 tags82_3 footprints82_3 labels82_3]
  exact value48_82

theorem checked49_82 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1b3) = (-470156025827292833641602528000) := by
  rw [← matrix82, ← score_eq49 B82 symmetric82 tags82_2 footprints82_2 labels82_2]
  exact value49_82

theorem checked51_82 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1b3) = (205399071593719031772573984000) := by
  rw [← matrix82, ← score_eq51 B82 symmetric82 tags82_2 footprints82_2 labels82_2]
  exact value51_82

private theorem matrix83 : B83 = Erdos23Enumeration.matrix 7 0x1001b3 := core_matrix 7 0x1001b3
private theorem symmetric83 : Symmetric B83 := by
  change ∀ a b : Fin 7, B83 a b = B83 b a
  decide +kernel

private theorem footprints83_2 : checkFootprintTags B83 2 tags83_2 = true := by decide +kernel
private theorem labels83_2 : checkTagLabels models2 tags83_2 = true := by decide +kernel

private theorem footprints83_3 : checkFootprintTags B83 3 tags83_3 = true := by decide +kernel
private theorem labels83_3 : checkTagLabels models3 tags83_3 = true := by decide +kernel

theorem checked29_83 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1001b3) = (0) := by
  rw [← matrix83, ← score_eq29 B83 symmetric83 tags83_3 footprints83_3 labels83_3]
  exact value29_83

theorem checked37_83 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1001b3) = (-1080226177472935354003004016000) := by
  rw [← matrix83, ← score_eq37 B83 symmetric83 tags83_3 footprints83_3 labels83_3]
  exact value37_83

theorem checked48_83 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1001b3) = (898429163375251834539869779200) := by
  rw [← matrix83, ← score_eq48 B83 symmetric83 tags83_3 footprints83_3 labels83_3]
  exact value48_83

theorem checked49_83 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1001b3) = (-143772306871550531241934944000) := by
  rw [← matrix83, ← score_eq49 B83 symmetric83 tags83_2 footprints83_2 labels83_2]
  exact value49_83

theorem checked51_83 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1001b3) = (205399071593719031772573984000) := by
  rw [← matrix83, ← score_eq51 B83 symmetric83 tags83_2 footprints83_2 labels83_2]
  exact value51_83

private theorem matrix84 : B84 = Erdos23Enumeration.matrix 7 0x5b3 := core_matrix 7 0x5b3
private theorem symmetric84 : Symmetric B84 := by
  change ∀ a b : Fin 7, B84 a b = B84 b a
  decide +kernel

private theorem footprints84_2 : checkFootprintTags B84 2 tags84_2 = true := by decide +kernel
private theorem labels84_2 : checkTagLabels models2 tags84_2 = true := by decide +kernel

private theorem footprints84_3 : checkFootprintTags B84 3 tags84_3 = true := by decide +kernel
private theorem labels84_3 : checkTagLabels models3 tags84_3 = true := by decide +kernel

theorem checked29_84 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x5b3) = (-118342753093386193776425683200) := by
  rw [← matrix84, ← score_eq29 B84 symmetric84 tags84_3 footprints84_3 labels84_3]
  exact value29_84

theorem checked37_84 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x5b3) = (-4290111811119011337301835347200) := by
  rw [← matrix84, ← score_eq37 B84 symmetric84 tags84_3 footprints84_3 labels84_3]
  exact value37_84

theorem checked48_84 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x5b3) = (-98316111050967740498205792000) := by
  rw [← matrix84, ← score_eq48 B84 symmetric84 tags84_3 footprints84_3 labels84_3]
  exact value48_84

theorem checked49_84 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x5b3) = (-707171892656719801968751248000) := by
  rw [← matrix84, ← score_eq49 B84 symmetric84 tags84_2 footprints84_2 labels84_2]
  exact value49_84

theorem checked51_84 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x5b3) = (596727571722585114333709756800) := by
  rw [← matrix84, ← score_eq51 B84 symmetric84 tags84_2 footprints84_2 labels84_2]
  exact value51_84

end Erdos23Certificate89H7Small
