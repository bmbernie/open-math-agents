import Erdos23Certificate100H8SmallCorePack4Rows000
import Erdos23Certificate100H8SmallCorePack4Rows008
import Erdos23Certificate100H8SmallCorePack4Rows016
import Erdos23Certificate100H8SmallCorePack4Rows024
import Erdos23Certificate100H8SmallCorePack4Rows032
import Erdos23Certificate100H8SmallCorePack4Rows040
import Erdos23Certificate100H8SmallCorePack4Rows048
import Erdos23Certificate100H8SmallCorePack4Rows056
import Erdos23Certificate100H8SmallCorePack4Rows064
import Erdos23Certificate100H8SmallCorePack4Rows072
import Erdos23Certificate100H8SmallCorePack4Rows080
import Erdos23Certificate100H8SmallCorePack4Rows088
import Erdos23Certificate100H8SmallCorePack4Rows096
import Erdos23Certificate100H8SmallCorePack4Rows104
import Erdos23Certificate100H8SmallCorePack4Rows112
import Erdos23Certificate100H8SmallCorePack4Rows120
import Erdos23Certificate100H8SmallCorePack4Rows128
import Erdos23Certificate100H8SmallCorePack4Rows136
import Erdos23Certificate100H8SmallCorePack4Rows144
import Erdos23Certificate100H8SmallCorePack4Rows152
import Erdos23Certificate100H8SmallCorePack4Rows160
import Erdos23Certificate100H8SmallCorePack4Rows168
import Erdos23Certificate100H8SmallCorePack4Rows176

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK4 (i : Fin 177) : packed4[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 104) 177 vectors4 i.val +
      packRow ((2 : Int) ^ 104) (fun _ : Fin 177 => (5492125100492399037932257446144 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK4, biasOK4]
  have hi : i.val < 177 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_72 j
  by_cases h88 : i.val < 88
  · let j : Fin 8 := ⟨i.val-80, by omega⟩
    have eq : j.val+80 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_80 j
  by_cases h96 : i.val < 96
  · let j : Fin 8 := ⟨i.val-88, by omega⟩
    have eq : j.val+88 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_88 j
  by_cases h104 : i.val < 104
  · let j : Fin 8 := ⟨i.val-96, by omega⟩
    have eq : j.val+96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_96 j
  by_cases h112 : i.val < 112
  · let j : Fin 8 := ⟨i.val-104, by omega⟩
    have eq : j.val+104 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_104 j
  by_cases h120 : i.val < 120
  · let j : Fin 8 := ⟨i.val-112, by omega⟩
    have eq : j.val+112 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_112 j
  by_cases h128 : i.val < 128
  · let j : Fin 8 := ⟨i.val-120, by omega⟩
    have eq : j.val+120 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_120 j
  by_cases h136 : i.val < 136
  · let j : Fin 8 := ⟨i.val-128, by omega⟩
    have eq : j.val+128 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_128 j
  by_cases h144 : i.val < 144
  · let j : Fin 8 := ⟨i.val-136, by omega⟩
    have eq : j.val+136 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_136 j
  by_cases h152 : i.val < 152
  · let j : Fin 8 := ⟨i.val-144, by omega⟩
    have eq : j.val+144 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_144 j
  by_cases h160 : i.val < 160
  · let j : Fin 8 := ⟨i.val-152, by omega⟩
    have eq : j.val+152 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_152 j
  by_cases h168 : i.val < 168
  · let j : Fin 8 := ⟨i.val-160, by omega⟩
    have eq : j.val+160 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_160 j
  by_cases h176 : i.val < 176
  · let j : Fin 8 := ⟨i.val-168, by omega⟩
    have eq : j.val+168 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK4_168 j
  let j : Fin 1 := ⟨i.val-176, by omega⟩
  have eq : j.val+176 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK4_176 j

theorem packCoeffOK4 : packCoeff4 = coefficient4 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 32276 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound4) sourceSized4 dotBound4 (by decide) rowOK4

theorem fastOK4 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast4 A tags = tg4 A tags := by
  unfold fast4 tg4
  rw [packCoeffOK4]

end Erdos23Certificate100H8SmallCore
