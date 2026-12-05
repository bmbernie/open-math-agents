import Erdos23Certificate100H8SmallCorePack7Rows000
import Erdos23Certificate100H8SmallCorePack7Rows008
import Erdos23Certificate100H8SmallCorePack7Rows016
import Erdos23Certificate100H8SmallCorePack7Rows024
import Erdos23Certificate100H8SmallCorePack7Rows032
import Erdos23Certificate100H8SmallCorePack7Rows040
import Erdos23Certificate100H8SmallCorePack7Rows048
import Erdos23Certificate100H8SmallCorePack7Rows056
import Erdos23Certificate100H8SmallCorePack7Rows064
import Erdos23Certificate100H8SmallCorePack7Rows072
import Erdos23Certificate100H8SmallCorePack7Rows080

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK7 (i : Fin 81) : packed7[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 108) 81 vectors7 i.val +
      packRow ((2 : Int) ^ 108) (fun _ : Fin 81 => (140996532043436402132401419918144 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK7, biasOK7]
  have hi : i.val < 81 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK7_72 j
  let j : Fin 1 := ⟨i.val-80, by omega⟩
  have eq : j.val+80 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK7_80 j

theorem packCoeffOK7 : packCoeff7 = coefficient7 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 44977 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound7) sourceSized7 dotBound7 (by decide) rowOK7

theorem fastOK7 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast7 A tags = tg7 A tags := by
  unfold fast7 tg7
  rw [packCoeffOK7]

end Erdos23Certificate100H8SmallCore
