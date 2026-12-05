import Erdos23Certificate100H8SmallCorePack2Rows000
import Erdos23Certificate100H8SmallCorePack2Rows008
import Erdos23Certificate100H8SmallCorePack2Rows016
import Erdos23Certificate100H8SmallCorePack2Rows024

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK2 (i : Fin 32) : packed2[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 107) 32 vectors2 i.val +
      packRow ((2 : Int) ^ 107) (fun _ : Fin 32 => (71055262816956163416769677820800 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK2, biasOK2]
  have hi : i.val < 32 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK2_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK2_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK2_16 j
  let j : Fin 8 := ⟨i.val-24, by omega⟩
  have eq : j.val+24 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK2_24 j

theorem packCoeffOK2 : packCoeff2 = coefficient2 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 57543 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound2) sourceSized2 dotBound2 (by decide) rowOK2

theorem fastOK2 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast2 A tags = tg2 A tags := by
  unfold fast2 tg2
  rw [packCoeffOK2]

end Erdos23Certificate100H8SmallCore
