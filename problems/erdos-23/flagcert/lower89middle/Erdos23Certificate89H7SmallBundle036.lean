import Erdos23Certificate89H7SmallNumeric036
import Erdos23Certificate89H7SmallNumeric010
import Erdos23Certificate89H7SmallNumeric011
import Erdos23Certificate89H7SmallNumeric033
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

private theorem matrix36 : B36 = Erdos23Enumeration.matrix 7 0x82113 := core_matrix 7 0x82113
private theorem symmetric36 : Symmetric B36 := by
  change ∀ a b : Fin 7, B36 a b = B36 b a
  decide +kernel

private theorem footprints36_2 : checkFootprintTags B36 2 tags36_2 = true := by decide +kernel
private theorem labels36_2 : checkTagLabels models2 tags36_2 = true := by decide +kernel

private theorem footprints36_3 : checkFootprintTags B36 3 tags36_3 = true := by decide +kernel
private theorem labels36_3 : checkTagLabels models3 tags36_3 = true := by decide +kernel

theorem checked29_36 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x82113) = (-745527067576688255874957849600) := by
  rw [← matrix36, ← score_eq29 B36 symmetric36 tags36_3 footprints36_3 labels36_3]
  exact value29_36

theorem checked37_36 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x82113) = (-219077445174408362500358400000) := by
  rw [← matrix36, ← score_eq37 B36 symmetric36 tags36_3 footprints36_3 labels36_3]
  exact value37_36

theorem checked48_36 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x82113) = (1477595734894150442332670092800) := by
  rw [← matrix36, ← score_eq48 B36 symmetric36 tags36_3 footprints36_3 labels36_3]
  exact value48_36

theorem checked49_36 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x82113) = (331211827113256034555103648000) := by
  rw [← matrix36, ← score_eq49 B36 symmetric36 tags36_2 footprints36_2 labels36_2]
  exact value49_36

theorem checked51_36 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x82113) = (-784297057549357072931607936000) := by
  rw [← matrix36, ← score_eq51 B36 symmetric36 tags36_2 footprints36_2 labels36_2]
  exact value51_36

private theorem matrix10 : B10 = Erdos23Enumeration.matrix 7 0x861 := core_matrix 7 0x861
private theorem symmetric10 : Symmetric B10 := by
  change ∀ a b : Fin 7, B10 a b = B10 b a
  decide +kernel

private theorem footprints10_2 : checkFootprintTags B10 2 tags10_2 = true := by decide +kernel
private theorem labels10_2 : checkTagLabels models2 tags10_2 = true := by decide +kernel

private theorem footprints10_3 : checkFootprintTags B10 3 tags10_3 = true := by decide +kernel
private theorem labels10_3 : checkTagLabels models3 tags10_3 = true := by decide +kernel

theorem checked29_10 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x861) = (85170087107672567488363814400) := by
  rw [← matrix10, ← score_eq29 B10 symmetric10 tags10_3 footprints10_3 labels10_3]
  exact value29_10

theorem checked37_10 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x861) = (-2606307482873319156802992844800) := by
  rw [← matrix10, ← score_eq37 B10 symmetric10 tags10_3 footprints10_3 labels10_3]
  exact value37_10

theorem checked48_10 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x861) = (-1314656483899980299548200192000) := by
  rw [← matrix10, ← score_eq48 B10 symmetric10 tags10_3 footprints10_3 labels10_3]
  exact value48_10

theorem checked49_10 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x861) = (20547522365491402567846560000) := by
  rw [← matrix10, ← score_eq49 B10 symmetric10 tags10_2 footprints10_2 labels10_2]
  exact value49_10

theorem checked51_10 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x861) = (-143952536825986365303596985600) := by
  rw [← matrix10, ← score_eq51 B10 symmetric10 tags10_2 footprints10_2 labels10_2]
  exact value51_10

private theorem matrix11 : B11 = Erdos23Enumeration.matrix 7 0x20861 := core_matrix 7 0x20861
private theorem symmetric11 : Symmetric B11 := by
  change ∀ a b : Fin 7, B11 a b = B11 b a
  decide +kernel

private theorem footprints11_2 : checkFootprintTags B11 2 tags11_2 = true := by decide +kernel
private theorem labels11_2 : checkTagLabels models2 tags11_2 = true := by decide +kernel

private theorem footprints11_3 : checkFootprintTags B11 3 tags11_3 = true := by decide +kernel
private theorem labels11_3 : checkTagLabels models3 tags11_3 = true := by decide +kernel

theorem checked29_11 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x20861) = (85170087107672567488363814400) := by
  rw [← matrix11, ← score_eq29 B11 symmetric11 tags11_3 footprints11_3 labels11_3]
  exact value29_11

theorem checked37_11 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x20861) = (2796734026247208897002277801600) := by
  rw [← matrix11, ← score_eq37 B11 symmetric11 tags11_3 footprints11_3 labels11_3]
  exact value37_11

theorem checked48_11 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x20861) = (60636268888534370129660284800) := by
  rw [← matrix11, ← score_eq48 B11 symmetric11 tags11_3 footprints11_3 labels11_3]
  exact value48_11

theorem checked49_11 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x20861) = (-94627861314955948089522720000) := by
  rw [← matrix11, ← score_eq49 B11 symmetric11 tags11_2 footprints11_2 labels11_2]
  exact value49_11

theorem checked51_11 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x20861) = (-101734937712938604284467488000) := by
  rw [← matrix11, ← score_eq51 B11 symmetric11 tags11_2 footprints11_2 labels11_2]
  exact value51_11

private theorem matrix33 : B33 = Erdos23Enumeration.matrix 7 0x13 := core_matrix 7 0x13
private theorem symmetric33 : Symmetric B33 := by
  change ∀ a b : Fin 7, B33 a b = B33 b a
  decide +kernel

private theorem footprints33_2 : checkFootprintTags B33 2 tags33_2 = true := by decide +kernel
private theorem labels33_2 : checkTagLabels models2 tags33_2 = true := by decide +kernel

private theorem footprints33_3 : checkFootprintTags B33 3 tags33_3 = true := by decide +kernel
private theorem labels33_3 : checkTagLabels models3 tags33_3 = true := by decide +kernel

theorem checked29_33 : certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 0x13) = (85170087107672567488363814400) := by
  rw [← matrix33, ← score_eq29 B33 symmetric33 tags33_3 footprints33_3 labels33_3]
  exact value29_33

theorem checked37_33 : certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 0x13) = (-2287191339816260421765118867200) := by
  rw [← matrix33, ← score_eq37 B33 symmetric33 tags33_3 footprints33_3 labels33_3]
  exact value37_33

theorem checked48_33 : certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 0x13) = (610090317556186784777428953600) := by
  rw [← matrix33, ← score_eq48 B33 symmetric33 tags33_3 footprints33_3 labels33_3]
  exact value48_33

theorem checked49_33 : certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 0x13) = (779544072752310803646944928000) := by
  rw [← matrix33, ← score_eq49 B33 symmetric33 tags33_2 footprints33_2 labels33_2]
  exact value49_33

theorem checked51_33 : certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 0x13) = (-143952536825986365303596985600) := by
  rw [← matrix33, ← score_eq51 B33 symmetric33 tags33_2 footprints33_2 labels33_2]
  exact value51_33

end Erdos23Certificate89H7Small
