import Erdos23Certificate89H7SmallNumeric031
import Erdos23Certificate89H7SmallNumeric012
import Erdos23Certificate89H7SmallNumeric020
import Erdos23Certificate89H7SmallNumeric066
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

private theorem matrix31 : B31 = Erdos23Enumeration.matrix 7 0x8408b := core_matrix 7 0x8408b
private theorem symmetric31 : Symmetric B31 := by
  change ∀ a b : Fin 7, B31 a b = B31 b a
  decide +kernel

private theorem footprints31_2 : checkFootprintTags B31 2 tags31_2 = true := by decide +kernel
private theorem labels31_2 : checkTagLabels models2 tags31_2 = true := by decide +kernel

private theorem footprints31_3 : checkFootprintTags B31 3 tags31_3 = true := by decide +kernel
private theorem labels31_3 : checkTagLabels models3 tags31_3 = true := by decide +kernel

theorem checked29_31 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x8408b) = (-546247199759115275116903468800) := by
  rw [← matrix31, ← score_eq29 B31 symmetric31 tags31_3 footprints31_3 labels31_3]
  exact value29_31

theorem checked37_31 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x8408b) = (-12797968942759527176693670950400) := by
  rw [← matrix31, ← score_eq37 B31 symmetric31 tags31_3 footprints31_3 labels31_3]
  exact value37_31

theorem checked48_31 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x8408b) = (-2405486790883135818046871020800) := by
  rw [← matrix31, ← score_eq48 B31 symmetric31 tags31_3 footprints31_3 labels31_3]
  exact value48_31

theorem checked49_31 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x8408b) = (-141062162741924619086004960000) := by
  rw [← matrix31, ← score_eq49 B31 symmetric31 tags31_2 footprints31_2 labels31_2]
  exact value49_31

theorem checked51_31 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x8408b) = (904937806636961228831105683200) := by
  rw [← matrix31, ← score_eq51 B31 symmetric31 tags31_2 footprints31_2 labels31_2]
  exact value51_31

private theorem matrix12 : B12 = Erdos23Enumeration.matrix 7 0x80861 := core_matrix 7 0x80861
private theorem symmetric12 : Symmetric B12 := by
  change ∀ a b : Fin 7, B12 a b = B12 b a
  decide +kernel

private theorem footprints12_2 : checkFootprintTags B12 2 tags12_2 = true := by decide +kernel
private theorem labels12_2 : checkTagLabels models2 tags12_2 = true := by decide +kernel

private theorem footprints12_3 : checkFootprintTags B12 3 tags12_3 = true := by decide +kernel
private theorem labels12_3 : checkTagLabels models3 tags12_3 = true := by decide +kernel

theorem checked29_12 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x80861) = (-549377871611792701209301785600) := by
  rw [← matrix12, ← score_eq29 B12 symmetric12 tags12_3 footprints12_3 labels12_3]
  exact value29_12

theorem checked37_12 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x80861) = (-5412034325883229969026681532800) := by
  rw [← matrix12, ← score_eq37 B12 symmetric12 tags12_3 footprints12_3 labels12_3]
  exact value37_12

theorem checked48_12 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x80861) = (1064325964555999968013556534400) := by
  rw [← matrix12, ← score_eq48 B12 symmetric12 tags12_3 footprints12_3 labels12_3]
  exact value48_12

theorem checked49_12 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x80861) = (15589104694978808211194592000) := by
  rw [← matrix12, ← score_eq49 B12 symmetric12 tags12_2 footprints12_2 labels12_2]
  exact value49_12

theorem checked51_12 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x80861) = (-356677631403199516815149606400) := by
  rw [← matrix12, ← score_eq51 B12 symmetric12 tags12_2 footprints12_2 labels12_2]
  exact value51_12

private theorem matrix20 : B20 = Erdos23Enumeration.matrix 7 0x84b := core_matrix 7 0x84b
private theorem symmetric20 : Symmetric B20 := by
  change ∀ a b : Fin 7, B20 a b = B20 b a
  decide +kernel

private theorem footprints20_2 : checkFootprintTags B20 2 tags20_2 = true := by decide +kernel
private theorem labels20_2 : checkTagLabels models2 tags20_2 = true := by decide +kernel

private theorem footprints20_3 : checkFootprintTags B20 3 tags20_3 = true := by decide +kernel
private theorem labels20_3 : checkTagLabels models3 tags20_3 = true := by decide +kernel

theorem checked29_20 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x84b) = (1207433914341362645620692240000) := by
  rw [← matrix20, ← score_eq29 B20 symmetric20 tags20_3 footprints20_3 labels20_3]
  exact value29_20

theorem checked37_20 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x84b) = (-3479593897784324736403508505600) := by
  rw [← matrix20, ← score_eq37 B20 symmetric20 tags20_3 footprints20_3 labels20_3]
  exact value37_20

theorem checked48_20 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x84b) = (-351967291824817980059998233600) := by
  rw [← matrix20, ← score_eq48 B20 symmetric20 tags20_3 footprints20_3 labels20_3]
  exact value48_20

theorem checked49_20 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x84b) = (-230490187273820344182615072000) := by
  rw [← matrix20, ← score_eq49 B20 symmetric20 tags20_2 footprints20_2 labels20_2]
  exact value49_20

theorem checked51_20 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x84b) = (-461628994956636314078941824000) := by
  rw [← matrix20, ← score_eq51 B20 symmetric20 tags20_2 footprints20_2 labels20_2]
  exact value51_20

private theorem matrix66 : B66 = Erdos23Enumeration.matrix 7 0x40473 := core_matrix 7 0x40473
private theorem symmetric66 : Symmetric B66 := by
  change ∀ a b : Fin 7, B66 a b = B66 b a
  decide +kernel

private theorem footprints66_2 : checkFootprintTags B66 2 tags66_2 = true := by decide +kernel
private theorem labels66_2 : checkTagLabels models2 tags66_2 = true := by decide +kernel

private theorem footprints66_3 : checkFootprintTags B66 3 tags66_3 = true := by decide +kernel
private theorem labels66_3 : checkTagLabels models3 tags66_3 = true := by decide +kernel

theorem checked29_66 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x40473) = (406156564918313044072132896000) := by
  rw [← matrix66, ← score_eq29 B66 symmetric66 tags66_3 footprints66_3 labels66_3]
  exact value29_66

theorem checked37_66 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x40473) = (-3595711437885415116479067964800) := by
  rw [← matrix66, ← score_eq37 B66 symmetric66 tags66_3 footprints66_3 labels66_3]
  exact value37_66

theorem checked48_66 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x40473) = (-314302408559858035209015446400) := by
  rw [← matrix66, ← score_eq48 B66 symmetric66 tags66_3 footprints66_3 labels66_3]
  exact value48_66

theorem checked49_66 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x40473) = (1778605589226874147677386064000) := by
  rw [← matrix66, ← score_eq49 B66 symmetric66 tags66_2 footprints66_2 labels66_2]
  exact value49_66

theorem checked51_66 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x40473) = (22090275217732614886461283200) := by
  rw [← matrix66, ← score_eq51 B66 symmetric66 tags66_2 footprints66_2 labels66_2]
  exact value51_66

end Erdos23Certificate89H7Small
