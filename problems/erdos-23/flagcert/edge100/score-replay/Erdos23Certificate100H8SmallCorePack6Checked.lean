import Erdos23Certificate100H8SmallCorePack6Rows000
import Erdos23Certificate100H8SmallCorePack6Rows008
import Erdos23Certificate100H8SmallCorePack6Rows016
import Erdos23Certificate100H8SmallCorePack6Rows024
import Erdos23Certificate100H8SmallCorePack6Rows032
import Erdos23Certificate100H8SmallCorePack6Rows040
import Erdos23Certificate100H8SmallCorePack6Rows048
import Erdos23Certificate100H8SmallCorePack6Rows056
import Erdos23Certificate100H8SmallCorePack6Rows064
import Erdos23Certificate100H8SmallCorePack6Rows072
import Erdos23Certificate100H8SmallCorePack6Rows080
import Erdos23Certificate100H8SmallCorePack6Rows088
import Erdos23Certificate100H8SmallCorePack6Rows096
import Erdos23Certificate100H8SmallCorePack6Rows104

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK6 (i : Fin 110) : packed6[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 109) 110 vectors6 i.val +
      packRow ((2 : Int) ^ 109) (fun _ : Fin 110 => (257139841291043240285837481273984 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK6, biasOK6]
  have hi : i.val < 110 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_72 j
  by_cases h88 : i.val < 88
  · let j : Fin 8 := ⟨i.val-80, by omega⟩
    have eq : j.val+80 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_80 j
  by_cases h96 : i.val < 96
  · let j : Fin 8 := ⟨i.val-88, by omega⟩
    have eq : j.val+88 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_88 j
  by_cases h104 : i.val < 104
  · let j : Fin 8 := ⟨i.val-96, by omega⟩
    have eq : j.val+96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK6_96 j
  let j : Fin 6 := ⟨i.val-104, by omega⟩
  have eq : j.val+104 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK6_104 j

theorem packCoeffOK6 : packCoeff6 = coefficient6 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 49202 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound6) sourceSized6 dotBound6 (by decide) rowOK6

theorem fastOK6 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast6 A tags = tg6 A tags := by
  unfold fast6 tg6
  rw [packCoeffOK6]

end Erdos23Certificate100H8SmallCore
