import Erdos23Certificate100H8SmallCorePack10Rows000
import Erdos23Certificate100H8SmallCorePack10Rows008
import Erdos23Certificate100H8SmallCorePack10Rows016
import Erdos23Certificate100H8SmallCorePack10Rows024
import Erdos23Certificate100H8SmallCorePack10Rows032
import Erdos23Certificate100H8SmallCorePack10Rows040
import Erdos23Certificate100H8SmallCorePack10Rows048
import Erdos23Certificate100H8SmallCorePack10Rows056

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK10 (i : Fin 57) : packed10[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 109) 57 vectors10 i.val +
      packRow ((2 : Int) ^ 109) (fun _ : Fin 57 => (167235036790527352163082615058944 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK10, biasOK10]
  have hi : i.val < 57 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK10_48 j
  let j : Fin 1 := ⟨i.val-56, by omega⟩
  have eq : j.val+56 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK10_56 j

theorem packCoeffOK10 : packCoeff10 = coefficient10 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 41638 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound10) sourceSized10 dotBound10 (by decide) rowOK10

theorem fastOK10 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast10 A tags = tg10 A tags := by
  unfold fast10 tg10
  rw [packCoeffOK10]

end Erdos23Certificate100H8SmallCore
