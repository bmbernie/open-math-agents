import Erdos23Certificate101To102H8CorePack36Rows000
import Erdos23Certificate101To102H8CorePack36Rows008
import Erdos23Certificate101To102H8CorePack36Rows016
import Erdos23Certificate101To102H8CorePack36Rows024
import Erdos23Certificate101To102H8CorePack36Rows032
import Erdos23Certificate101To102H8CorePack36Rows040
import Erdos23Certificate101To102H8CorePack36Rows048
import Erdos23Certificate101To102H8CorePack36Rows056

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK36 (i : Fin 57) : packed36[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 98) 57 vectors36 i.val +
      packRow ((2 : Int) ^ 98) (fun _ : Fin 57 => (88289610955783307260031597184 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK36, biasOK36]
  have hi : i.val < 57 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK36_48 j
  let j : Fin 1 := ⟨i.val-56, by omega⟩
  have eq : j.val+56 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK36_56 j

theorem packCoeffOK36 : packCoeff36 = coefficient36 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 55731 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound36) sourceSized36 dotBound36 (by decide) rowOK36

theorem fastOK36 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast36 A tags = tg36 A tags := by
  unfold fast36 tg36
  rw [packCoeffOK36]

end Erdos23Certificate101To102H8Core
