import Erdos23Certificate90H8CorePack51Rows000
import Erdos23Certificate90H8CorePack51Rows008
import Erdos23Certificate90H8CorePack51Rows016
import Erdos23Certificate90H8CorePack51Rows024
import Erdos23Certificate90H8CorePack51Rows032
import Erdos23Certificate90H8CorePack51Rows040
import Erdos23Certificate90H8CorePack51Rows048
import Erdos23Certificate90H8CorePack51Rows056
import Erdos23Certificate90H8CorePack51Rows064
import Erdos23Certificate90H8CorePack51Rows072
import Erdos23Certificate90H8CorePack51Rows080
import Erdos23Certificate90H8CorePack51Rows088
import Erdos23Certificate90H8CorePack51Rows096
import Erdos23Certificate90H8CorePack51Rows104
import Erdos23Certificate90H8CorePack51Rows112
import Erdos23Certificate90H8CorePack51Rows120
import Erdos23Certificate90H8CorePack51Rows128
import Erdos23Certificate90H8CorePack51Rows136
import Erdos23Certificate90H8CorePack51Rows144
import Erdos23Certificate90H8CorePack51Rows152
import Erdos23Certificate90H8CorePack51Rows160
import Erdos23Certificate90H8CorePack51Rows168
import Erdos23Certificate90H8CorePack51Rows176

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK51 (i : Fin 177) : packed51[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 97) 177 vectors51 i.val +
      packRow ((2 : Int) ^ 97) (fun _ : Fin 177 => (47161481525490731935733524800 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK51, biasOK51]
  have hi : i.val < 177 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_72 j
  by_cases h88 : i.val < 88
  · let j : Fin 8 := ⟨i.val-80, by omega⟩
    have eq : j.val+80 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_80 j
  by_cases h96 : i.val < 96
  · let j : Fin 8 := ⟨i.val-88, by omega⟩
    have eq : j.val+88 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_88 j
  by_cases h104 : i.val < 104
  · let j : Fin 8 := ⟨i.val-96, by omega⟩
    have eq : j.val+96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_96 j
  by_cases h112 : i.val < 112
  · let j : Fin 8 := ⟨i.val-104, by omega⟩
    have eq : j.val+104 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_104 j
  by_cases h120 : i.val < 120
  · let j : Fin 8 := ⟨i.val-112, by omega⟩
    have eq : j.val+112 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_112 j
  by_cases h128 : i.val < 128
  · let j : Fin 8 := ⟨i.val-120, by omega⟩
    have eq : j.val+120 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_120 j
  by_cases h136 : i.val < 136
  · let j : Fin 8 := ⟨i.val-128, by omega⟩
    have eq : j.val+128 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_128 j
  by_cases h144 : i.val < 144
  · let j : Fin 8 := ⟨i.val-136, by omega⟩
    have eq : j.val+136 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_136 j
  by_cases h152 : i.val < 152
  · let j : Fin 8 := ⟨i.val-144, by omega⟩
    have eq : j.val+144 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_144 j
  by_cases h160 : i.val < 160
  · let j : Fin 8 := ⟨i.val-152, by omega⟩
    have eq : j.val+152 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_152 j
  by_cases h168 : i.val < 168
  · let j : Fin 8 := ⟨i.val-160, by omega⟩
    have eq : j.val+160 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_160 j
  by_cases h176 : i.val < 176
  · let j : Fin 8 := ⟨i.val-168, by omega⟩
    have eq : j.val+168 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK51_168 j
  let j : Fin 1 := ⟨i.val-176, by omega⟩
  have eq : j.val+176 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK51_176 j

theorem packCoeffOK51 : packCoeff51 = coefficient51 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 44530 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound51) sourceSized51 dotBound51 (by decide) rowOK51

theorem fastOK51 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast51 A tags = tg51 A tags := by
  unfold fast51 tg51
  rw [packCoeffOK51]

end Erdos23Certificate90H8Core
