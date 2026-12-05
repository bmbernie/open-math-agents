import Erdos23Certificate89H7SmallNumeric071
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

private theorem matrix71 : B71 = Erdos23Enumeration.matrix 7 0x80873 := core_matrix 7 0x80873
private theorem symmetric71 : Symmetric B71 := by
  change ∀ a b : Fin 7, B71 a b = B71 b a
  decide +kernel

private theorem footprints71_2 : checkFootprintTags B71 2 tags71_2 = true := by decide +kernel
private theorem labels71_2 : checkTagLabels models2 tags71_2 = true := by decide +kernel

private theorem footprints71_3 : checkFootprintTags B71 3 tags71_3 = true := by decide +kernel
private theorem labels71_3 : checkTagLabels models3 tags71_3 = true := by decide +kernel

theorem checked29_71 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x80873) = (895355648268914974026892406400) := by
  rw [← matrix71, ← score_eq29 B71 symmetric71 tags71_3 footprints71_3 labels71_3]
  exact value29_71

theorem checked37_71 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x80873) = (-1312475001981582142722678105600) := by
  rw [← matrix71, ← score_eq37 B71 symmetric71 tags71_3 footprints71_3 labels71_3]
  exact value37_71

theorem checked48_71 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x80873) = (-553719748353381615767264025600) := by
  rw [← matrix71, ← score_eq48 B71 symmetric71 tags71_3 footprints71_3 labels71_3]
  exact value48_71

theorem checked49_71 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x80873) = (353593448509019607439445664000) := by
  rw [← matrix71, ← score_eq49 B71 symmetric71 tags71_2 footprints71_2 labels71_2]
  exact value49_71

theorem checked51_71 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x80873) = (265751188234251636228535238400) := by
  rw [← matrix71, ← score_eq51 B71 symmetric71 tags71_2 footprints71_2 labels71_2]
  exact value51_71

end Erdos23Certificate89H7Small
