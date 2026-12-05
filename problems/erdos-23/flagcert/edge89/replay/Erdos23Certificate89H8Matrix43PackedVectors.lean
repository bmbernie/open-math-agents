import Erdos23Certificate89H8Matrix43PackedVectorsWindow000
import Erdos23Certificate89H8Matrix43PackedVectorsWindow004
import Erdos23Certificate89H8Matrix43PackedVectorsWindow008
import Erdos23Certificate89H8Matrix43PackedVectorsWindow012
import Erdos23Certificate89H8Matrix43PackedVectorsWindow016
import Erdos23Certificate89H8Matrix43PackedVectorsWindow020
import Erdos23Certificate89H8Matrix43PackedVectorsWindow024
import Erdos23Certificate89H8Matrix43PackedVectorsWindow028
import Erdos23Certificate89H8Matrix43PackedVectorsWindow032
import Erdos23Certificate89H8Matrix43PackedVectorsWindow036

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem packedInputsOK43 : packedInputs43 = expectedPacks43 := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < 40
  · skip
    by_cases below : i < 4
    · let j : Fin 4 := ⟨i-0, by omega⟩
      have index : j.val+0 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_0 j
    by_cases below : i < 8
    · let j : Fin 4 := ⟨i-4, by omega⟩
      have index : j.val+4 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_4 j
    by_cases below : i < 12
    · let j : Fin 4 := ⟨i-8, by omega⟩
      have index : j.val+8 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_8 j
    by_cases below : i < 16
    · let j : Fin 4 := ⟨i-12, by omega⟩
      have index : j.val+12 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_12 j
    by_cases below : i < 20
    · let j : Fin 4 := ⟨i-16, by omega⟩
      have index : j.val+16 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_16 j
    by_cases below : i < 24
    · let j : Fin 4 := ⟨i-20, by omega⟩
      have index : j.val+20 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_20 j
    by_cases below : i < 28
    · let j : Fin 4 := ⟨i-24, by omega⟩
      have index : j.val+24 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_24 j
    by_cases below : i < 32
    · let j : Fin 4 := ⟨i-28, by omega⟩
      have index : j.val+28 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_28 j
    by_cases below : i < 36
    · let j : Fin 4 := ⟨i-32, by omega⟩
      have index : j.val+32 = i := by dsimp [j] <;> omega
      simpa only [index] using packWindow43_32 j
    let j : Fin 4 := ⟨i-36, by omega⟩
    have index : j.val+36 = i := by dsimp [j] <;> omega
    simpa only [index] using packWindow43_36 j
  · have a : packedInputs43[i]? = none := List.getElem?_eq_none
      (show 40 ≤ i from Nat.le_of_not_gt inside)
    have b : expectedPacks43[i]? = none := List.getElem?_eq_none
      (show 40 ≤ i from Nat.le_of_not_gt inside)
    exact a.trans b.symm

end Erdos23Certificate89H8Core

