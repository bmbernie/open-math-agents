import Erdos23Certificate100H8SmallCorePack8Rows000
import Erdos23Certificate100H8SmallCorePack8Rows008
import Erdos23Certificate100H8SmallCorePack8Rows016
import Erdos23Certificate100H8SmallCorePack8Rows024
import Erdos23Certificate100H8SmallCorePack8Rows032
import Erdos23Certificate100H8SmallCorePack8Rows040
import Erdos23Certificate100H8SmallCorePack8Rows048
import Erdos23Certificate100H8SmallCorePack8Rows056
import Erdos23Certificate100H8SmallCorePack8Rows064

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK8 (i : Fin 67) : packed8[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 108) 67 vectors8 i.val +
      packRow ((2 : Int) ^ 108) (fun _ : Fin 67 => (94442564077557337666514845872000 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK8, biasOK8]
  have hi : i.val < 67 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK8_56 j
  let j : Fin 3 := ⟨i.val-64, by omega⟩
  have eq : j.val+64 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK8_64 j

theorem packCoeffOK8 : packCoeff8 = coefficient8 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 54645 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound8) sourceSized8 dotBound8 (by decide) rowOK8

theorem fastOK8 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast8 A tags = tg8 A tags := by
  unfold fast8 tg8
  rw [packCoeffOK8]

end Erdos23Certificate100H8SmallCore
