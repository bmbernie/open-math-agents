import Erdos23Certificate100H8SmallCorePack9Rows000
import Erdos23Certificate100H8SmallCorePack9Rows008
import Erdos23Certificate100H8SmallCorePack9Rows016
import Erdos23Certificate100H8SmallCorePack9Rows024
import Erdos23Certificate100H8SmallCorePack9Rows032
import Erdos23Certificate100H8SmallCorePack9Rows040
import Erdos23Certificate100H8SmallCorePack9Rows048
import Erdos23Certificate100H8SmallCorePack9Rows056
import Erdos23Certificate100H8SmallCorePack9Rows064

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK9 (i : Fin 70) : packed9[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 109) 70 vectors9 i.val +
      packRow ((2 : Int) ^ 109) (fun _ : Fin 70 => (202152790936650250955235106324800 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK9, biasOK9]
  have hi : i.val < 70 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK9_56 j
  let j : Fin 6 := ⟨i.val-64, by omega⟩
  have eq : j.val+64 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK9_64 j

theorem packCoeffOK9 : packCoeff9 = coefficient9 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 48070 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound9) sourceSized9 dotBound9 (by decide) rowOK9

theorem fastOK9 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast9 A tags = tg9 A tags := by
  unfold fast9 tg9
  rw [packCoeffOK9]

end Erdos23Certificate100H8SmallCore
