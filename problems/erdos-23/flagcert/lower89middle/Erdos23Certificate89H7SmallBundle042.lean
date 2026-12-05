import Erdos23Certificate89H7SmallNumeric042
import Erdos23Certificate89H7SmallNumeric026
import Erdos23Certificate89H7SmallNumeric032
import Erdos23Certificate89H7SmallNumeric075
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

private theorem matrix42 : B42 = Erdos23Enumeration.matrix 7 0x313 := core_matrix 7 0x313
private theorem symmetric42 : Symmetric B42 := by
  change ∀ a b : Fin 7, B42 a b = B42 b a
  decide +kernel

private theorem footprints42_2 : checkFootprintTags B42 2 tags42_2 = true := by decide +kernel
private theorem labels42_2 : checkTagLabels models2 tags42_2 = true := by decide +kernel

private theorem footprints42_3 : checkFootprintTags B42 3 tags42_3 = true := by decide +kernel
private theorem labels42_3 : checkTagLabels models3 tags42_3 = true := by decide +kernel

theorem checked29_42 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x313) = (-2555102613230177024650914432000) := by
  rw [← matrix42, ← score_eq29 B42 symmetric42 tags42_3 footprints42_3 labels42_3]
  exact value29_42

theorem checked37_42 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x313) = (1587288663038814500299594752000) := by
  rw [← matrix42, ← score_eq37 B42 symmetric42 tags42_3 footprints42_3 labels42_3]
  exact value37_42

theorem checked48_42 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x313) = (239265112443595010756960592000) := by
  rw [← matrix42, ← score_eq48 B42 symmetric42 tags42_3 footprints42_3 labels42_3]
  exact value48_42

theorem checked49_42 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x313) = (1508195689494108552928599840000) := by
  rw [← matrix42, ← score_eq49 B42 symmetric42 tags42_2 footprints42_2 labels42_2]
  exact value49_42

theorem checked51_42 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x313) = (-1064167782133998570831101376000) := by
  rw [← matrix42, ← score_eq51 B42 symmetric42 tags42_2 footprints42_2 labels42_2]
  exact value51_42

private theorem matrix26 : B26 = Erdos23Enumeration.matrix 7 0x2088b := core_matrix 7 0x2088b
private theorem symmetric26 : Symmetric B26 := by
  change ∀ a b : Fin 7, B26 a b = B26 b a
  decide +kernel

private theorem footprints26_2 : checkFootprintTags B26 2 tags26_2 = true := by decide +kernel
private theorem labels26_2 : checkTagLabels models2 tags26_2 = true := by decide +kernel

private theorem footprints26_3 : checkFootprintTags B26 3 tags26_3 = true := by decide +kernel
private theorem labels26_3 : checkTagLabels models3 tags26_3 = true := by decide +kernel

theorem checked29_26 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x2088b) = (-633518642184641007832408694400) := by
  rw [← matrix26, ← score_eq29 B26 symmetric26 tags26_3 footprints26_3 labels26_3]
  exact value29_26

theorem checked37_26 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x2088b) = (1922743349755618590486394416000) := by
  rw [← matrix26, ← score_eq37 B26 symmetric26 tags26_3 footprints26_3 labels26_3]
  exact value37_26

theorem checked48_26 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x2088b) = (-619262838271701873187143004800) := by
  rw [← matrix26, ← score_eq48 B26 symmetric26 tags26_3 footprints26_3 labels26_3]
  exact value48_26

theorem checked49_26 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x2088b) = (-473149535352928492954962528000) := by
  rw [← matrix26, ← score_eq49 B26 symmetric26 tags26_2 footprints26_2 labels26_2]
  exact value49_26

theorem checked51_26 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x2088b) = (859080912908330165855172940800) := by
  rw [← matrix26, ← score_eq51 B26 symmetric26 tags26_2 footprints26_2 labels26_2]
  exact value51_26

private theorem matrix32 : B32 = Erdos23Enumeration.matrix 7 0x10408b := core_matrix 7 0x10408b
private theorem symmetric32 : Symmetric B32 := by
  change ∀ a b : Fin 7, B32 a b = B32 b a
  decide +kernel

private theorem footprints32_2 : checkFootprintTags B32 2 tags32_2 = true := by decide +kernel
private theorem labels32_2 : checkTagLabels models2 tags32_2 = true := by decide +kernel

private theorem footprints32_3 : checkFootprintTags B32 3 tags32_3 = true := by decide +kernel
private theorem labels32_3 : checkTagLabels models3 tags32_3 = true := by decide +kernel

theorem checked29_32 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x10408b) = (1511856040446462533260162032000) := by
  rw [← matrix32, ← score_eq29 B32 symmetric32 tags32_3 footprints32_3 labels32_3]
  exact value29_32

theorem checked37_32 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x10408b) = (-2042638031803489341105141734400) := by
  rw [← matrix32, ← score_eq37 B32 symmetric32 tags32_3 footprints32_3 labels32_3]
  exact value37_32

theorem checked48_32 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x10408b) = (-1661306652117309767655460636800) := by
  rw [← matrix32, ← score_eq48 B32 symmetric32 tags32_3 footprints32_3 labels32_3]
  exact value48_32

theorem checked49_32 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x10408b) = (-567457307525423266236519696000) := by
  rw [← matrix32, ← score_eq49 B32 symmetric32 tags32_2 footprints32_2 labels32_2]
  exact value49_32

theorem checked51_32 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x10408b) = (49678217950167832442330390400) := by
  rw [← matrix32, ← score_eq51 B32 symmetric32 tags32_2 footprints32_2 labels32_2]
  exact value51_32

private theorem matrix75 : B75 = Erdos23Enumeration.matrix 7 0x84073 := core_matrix 7 0x84073
private theorem symmetric75 : Symmetric B75 := by
  change ∀ a b : Fin 7, B75 a b = B75 b a
  decide +kernel

private theorem footprints75_2 : checkFootprintTags B75 2 tags75_2 = true := by decide +kernel
private theorem labels75_2 : checkTagLabels models2 tags75_2 = true := by decide +kernel

private theorem footprints75_3 : checkFootprintTags B75 3 tags75_3 = true := by decide +kernel
private theorem labels75_3 : checkTagLabels models3 tags75_3 = true := by decide +kernel

theorem checked29_75 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x84073) = (2977691983540088624723505715200) := by
  rw [← matrix75, ← score_eq29 B75 symmetric75 tags75_3 footprints75_3 labels75_3]
  exact value29_75

theorem checked37_75 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x84073) = (-950803440726761641975746067200) := by
  rw [← matrix75, ← score_eq37 B75 symmetric75 tags75_3 footprints75_3 labels75_3]
  exact value37_75

theorem checked48_75 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x84073) = (-3850831514688191013265549756800) := by
  rw [← matrix75, ← score_eq48 B75 symmetric75 tags75_3 footprints75_3 labels75_3]
  exact value48_75

theorem checked49_75 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x84073) = (175783467529277861940862560000) := by
  rw [← matrix75, ← score_eq49 B75 symmetric75 tags75_2 footprints75_2 labels75_2]
  exact value49_75

theorem checked51_75 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x84073) = (235267269434712575200049817600) := by
  rw [← matrix75, ← score_eq51 B75 symmetric75 tags75_2 footprints75_2 labels75_2]
  exact value51_75

end Erdos23Certificate89H7Small
