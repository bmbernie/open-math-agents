import Erdos23Certificate89H7SmallNumeric044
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

private theorem matrix44 : B44 = Erdos23Enumeration.matrix 7 0x713 := core_matrix 7 0x713
private theorem symmetric44 : Symmetric B44 := by
  change ∀ a b : Fin 7, B44 a b = B44 b a
  decide +kernel

private theorem footprints44_2 : checkFootprintTags B44 2 tags44_2 = true := by decide +kernel
private theorem labels44_2 : checkTagLabels models2 tags44_2 = true := by decide +kernel

private theorem footprints44_3 : checkFootprintTags B44 3 tags44_3 = true := by decide +kernel
private theorem labels44_3 : checkTagLabels models3 tags44_3 = true := by decide +kernel

theorem checked29_44 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x713) = (354234988131729372353972563200) := by
  rw [← matrix44, ← score_eq29 B44 symmetric44 tags44_3 footprints44_3 labels44_3]
  exact value29_44

theorem checked37_44 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x713) = (4900955635690986876448720953600) := by
  rw [← matrix44, ← score_eq37 B44 symmetric44 tags44_3 footprints44_3 labels44_3]
  exact value37_44

theorem checked48_44 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x713) = (-787188880721609326021022438400) := by
  rw [← matrix44, ← score_eq48 B44 symmetric44 tags44_3 footprints44_3 labels44_3]
  exact value48_44

theorem checked49_44 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x713) = (648093231678346454432401200000) := by
  rw [← matrix44, ← score_eq49 B44 symmetric44 tags44_2 footprints44_2 labels44_2]
  exact value49_44

theorem checked51_44 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x713) = (-374476044699813436126313212800) := by
  rw [← matrix44, ← score_eq51 B44 symmetric44 tags44_2 footprints44_2 labels44_2]
  exact value51_44

end Erdos23Certificate89H7Small
