import Erdos23Certificate100H8SmallCorePack1Rows000
import Erdos23Certificate100H8SmallCorePack1Rows008
import Erdos23Certificate100H8SmallCorePack1Rows016
import Erdos23Certificate100H8SmallCorePack1Rows024
import Erdos23Certificate100H8SmallCorePack1Rows032
import Erdos23Certificate100H8SmallCorePack1Rows040
import Erdos23Certificate100H8SmallCorePack1Rows048

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK1 (i : Fin 50) : packed1[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 104) 50 vectors1 i.val +
      packRow ((2 : Int) ^ 104) (fun _ : Fin 50 => (7233421883248719597012876000000 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK1, biasOK1]
  have hi : i.val < 50 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK1_40 j
  let j : Fin 2 := ⟨i.val-48, by omega⟩
  have eq : j.val+48 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK1_48 j

theorem packCoeffOK1 : packCoeff1 = coefficient1 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 49950 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound1) sourceSized1 dotBound1 (by decide) rowOK1

theorem fastOK1 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast1 A tags = tg1 A tags := by
  unfold fast1 tg1
  rw [packCoeffOK1]

end Erdos23Certificate100H8SmallCore
