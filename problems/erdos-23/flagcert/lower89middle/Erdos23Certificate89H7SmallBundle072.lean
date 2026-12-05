import Erdos23Certificate89H7SmallNumeric072
import Erdos23Certificate89H7SmallNumeric021
import Erdos23Certificate89H7SmallNumeric060
import Erdos23Certificate89H7SmallNumeric061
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

private theorem matrix72 : B72 = Erdos23Enumeration.matrix 7 0x2073 := core_matrix 7 0x2073
private theorem symmetric72 : Symmetric B72 := by
  change ∀ a b : Fin 7, B72 a b = B72 b a
  decide +kernel

private theorem footprints72_2 : checkFootprintTags B72 2 tags72_2 = true := by decide +kernel
private theorem labels72_2 : checkTagLabels models2 tags72_2 = true := by decide +kernel

private theorem footprints72_3 : checkFootprintTags B72 3 tags72_3 = true := by decide +kernel
private theorem labels72_3 : checkTagLabels models3 tags72_3 = true := by decide +kernel

theorem checked29_72 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x2073) = (-590836226940648093832639027200) := by
  rw [← matrix72, ← score_eq29 B72 symmetric72 tags72_3 footprints72_3 labels72_3]
  exact value29_72

theorem checked37_72 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x2073) = (5132131995979475467207556313600) := by
  rw [← matrix72, ← score_eq37 B72 symmetric72 tags72_3 footprints72_3 labels72_3]
  exact value37_72

theorem checked48_72 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x2073) = (296423438486109761141608339200) := by
  rw [← matrix72, ← score_eq48 B72 symmetric72 tags72_3 footprints72_3 labels72_3]
  exact value48_72

theorem checked49_72 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x2073) = (-426360725829621279482230368000) := by
  rw [← matrix72, ← score_eq49 B72 symmetric72 tags72_2 footprints72_2 labels72_2]
  exact value49_72

theorem checked51_72 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x2073) = (577443093816453901093672876800) := by
  rw [← matrix72, ← score_eq51 B72 symmetric72 tags72_2 footprints72_2 labels72_2]
  exact value51_72

private theorem matrix21 : B21 = Erdos23Enumeration.matrix 7 0x1084b := core_matrix 7 0x1084b
private theorem symmetric21 : Symmetric B21 := by
  change ∀ a b : Fin 7, B21 a b = B21 b a
  decide +kernel

private theorem footprints21_2 : checkFootprintTags B21 2 tags21_2 = true := by decide +kernel
private theorem labels21_2 : checkTagLabels models2 tags21_2 = true := by decide +kernel

private theorem footprints21_3 : checkFootprintTags B21 3 tags21_3 = true := by decide +kernel
private theorem labels21_3 : checkTagLabels models3 tags21_3 = true := by decide +kernel

theorem checked29_21 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x1084b) = (866477646463083439724407036800) := by
  rw [← matrix21, ← score_eq29 B21 symmetric21 tags21_3 footprints21_3 labels21_3]
  exact value29_21

theorem checked37_21 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x1084b) = (-14877684142488239379122125094400) := by
  rw [← matrix21, ← score_eq37 B21 symmetric21 tags21_3 footprints21_3 labels21_3]
  exact value37_21

theorem checked48_21 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x1084b) = (-4171730716950205635537077289600) := by
  rw [← matrix21, ← score_eq48 B21 symmetric21 tags21_3 footprints21_3 labels21_3]
  exact value48_21

theorem checked49_21 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x1084b) = (-1974255458532953147576141040000) := by
  rw [← matrix21, ← score_eq49 B21 symmetric21 tags21_2 footprints21_2 labels21_2]
  exact value49_21

theorem checked51_21 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x1084b) = (-296041377218255580683769782400) := by
  rw [← matrix21, ← score_eq51 B21 symmetric21 tags21_2 footprints21_2 labels21_2]
  exact value51_21

private theorem matrix60 : B60 = Erdos23Enumeration.matrix 7 0xc033 := core_matrix 7 0xc033
private theorem symmetric60 : Symmetric B60 := by
  change ∀ a b : Fin 7, B60 a b = B60 b a
  decide +kernel

private theorem footprints60_2 : checkFootprintTags B60 2 tags60_2 = true := by decide +kernel
private theorem labels60_2 : checkTagLabels models2 tags60_2 = true := by decide +kernel

private theorem footprints60_3 : checkFootprintTags B60 3 tags60_3 = true := by decide +kernel
private theorem labels60_3 : checkTagLabels models3 tags60_3 = true := by decide +kernel

theorem checked29_60 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0xc033) = (84192641439810050489632012800) := by
  rw [← matrix60, ← score_eq29 B60 symmetric60 tags60_3 footprints60_3 labels60_3]
  exact value29_60

theorem checked37_60 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0xc033) = (-3559260998376929231346950035200) := by
  rw [← matrix60, ← score_eq37 B60 symmetric60 tags60_3 footprints60_3 labels60_3]
  exact value37_60

theorem checked48_60 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0xc033) = (536815915157538973136319955200) := by
  rw [← matrix60, ← score_eq48 B60 symmetric60 tags60_3 footprints60_3 labels60_3]
  exact value48_60

theorem checked49_60 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0xc033) = (149072978754499238857723536000) := by
  rw [← matrix60, ← score_eq49 B60 symmetric60 tags60_2 footprints60_2 labels60_2]
  exact value49_60

theorem checked51_60 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0xc033) = (-110351921304740136546812918400) := by
  rw [← matrix60, ← score_eq51 B60 symmetric60 tags60_2 footprints60_2 labels60_2]
  exact value51_60

private theorem matrix61 : B61 = Erdos23Enumeration.matrix 7 0x84033 := core_matrix 7 0x84033
private theorem symmetric61 : Symmetric B61 := by
  change ∀ a b : Fin 7, B61 a b = B61 b a
  decide +kernel

private theorem footprints61_2 : checkFootprintTags B61 2 tags61_2 = true := by decide +kernel
private theorem labels61_2 : checkTagLabels models2 tags61_2 = true := by decide +kernel

private theorem footprints61_3 : checkFootprintTags B61 3 tags61_3 = true := by decide +kernel
private theorem labels61_3 : checkTagLabels models3 tags61_3 = true := by decide +kernel

theorem checked29_61 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x84033) = (0) := by
  rw [← matrix61, ← score_eq29 B61 symmetric61 tags61_3 footprints61_3 labels61_3]
  exact value29_61

theorem checked37_61 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x84033) = (189713400054409370480539968000) := by
  rw [← matrix61, ← score_eq37 B61 symmetric61 tags61_3 footprints61_3 labels61_3]
  exact value37_61

theorem checked48_61 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x84033) = (987216717219122139068317152000) := by
  rw [← matrix61, ← score_eq48 B61 symmetric61 tags61_3 footprints61_3 labels61_3]
  exact value48_61

theorem checked49_61 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x84033) = (1182371764198722154029270144000) := by
  rw [← matrix61, ← score_eq49 B61 symmetric61 tags61_2 footprints61_2 labels61_2]
  exact value49_61

theorem checked51_61 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x84033) = (-717699184921811937325201459200) := by
  rw [← matrix61, ← score_eq51 B61 symmetric61 tags61_2 footprints61_2 labels61_2]
  exact value51_61

end Erdos23Certificate89H7Small
