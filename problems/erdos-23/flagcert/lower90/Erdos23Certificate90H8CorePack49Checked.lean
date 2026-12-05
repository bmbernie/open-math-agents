import Erdos23Certificate90H8CorePack49Rows000
import Erdos23Certificate90H8CorePack49Rows008
import Erdos23Certificate90H8CorePack49Rows016
import Erdos23Certificate90H8CorePack49Rows024
import Erdos23Certificate90H8CorePack49Rows032
import Erdos23Certificate90H8CorePack49Rows040
import Erdos23Certificate90H8CorePack49Rows048
import Erdos23Certificate90H8CorePack49Rows056
import Erdos23Certificate90H8CorePack49Rows064
import Erdos23Certificate90H8CorePack49Rows072
import Erdos23Certificate90H8CorePack49Rows080
import Erdos23Certificate90H8CorePack49Rows088
import Erdos23Certificate90H8CorePack49Rows096
import Erdos23Certificate90H8CorePack49Rows104

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK49 (i : Fin 110) : packed49[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 101) 110 vectors49 i.val +
      packRow ((2 : Int) ^ 101) (fun _ : Fin 110 => (1043202489753765641315671214592 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK49, biasOK49]
  have hi : i.val < 110 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_72 j
  by_cases h88 : i.val < 88
  · let j : Fin 8 := ⟨i.val-80, by omega⟩
    have eq : j.val+80 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_80 j
  by_cases h96 : i.val < 96
  · let j : Fin 8 := ⟨i.val-88, by omega⟩
    have eq : j.val+88 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_88 j
  by_cases h104 : i.val < 104
  · let j : Fin 8 := ⟨i.val-96, by omega⟩
    have eq : j.val+96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK49_96 j
  let j : Fin 6 := ⟨i.val-104, by omega⟩
  have eq : j.val+104 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK49_104 j

theorem packCoeffOK49 : packCoeff49 = coefficient49 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 48092 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound49) sourceSized49 dotBound49 (by decide) rowOK49

theorem fastOK49 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast49 A tags = tg49 A tags := by
  unfold fast49 tg49
  rw [packCoeffOK49]

end Erdos23Certificate90H8Core
