import Erdos23Certificate90H8CorePack46Rows000
import Erdos23Certificate90H8CorePack46Rows008
import Erdos23Certificate90H8CorePack46Rows016
import Erdos23Certificate90H8CorePack46Rows024
import Erdos23Certificate90H8CorePack46Rows032
import Erdos23Certificate90H8CorePack46Rows040
import Erdos23Certificate90H8CorePack46Rows048
import Erdos23Certificate90H8CorePack46Rows056
import Erdos23Certificate90H8CorePack46Rows064
import Erdos23Certificate90H8CorePack46Rows072
import Erdos23Certificate90H8CorePack46Rows080

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK46 (i : Fin 81) : packed46[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 102) 81 vectors46 i.val +
      packRow ((2 : Int) ^ 102) (fun _ : Fin 81 => (1437107206567727315510061211776 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK46, biasOK46]
  have hi : i.val < 81 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_56 j
  by_cases h72 : i.val < 72
  · let j : Fin 8 := ⟨i.val-64, by omega⟩
    have eq : j.val+64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_64 j
  by_cases h80 : i.val < 80
  · let j : Fin 8 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK46_72 j
  let j : Fin 1 := ⟨i.val-80, by omega⟩
  have eq : j.val+80 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK46_80 j

theorem packCoeffOK46 : packCoeff46 = coefficient46 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 51293 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound46) sourceSized46 dotBound46 (by decide) rowOK46

theorem fastOK46 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast46 A tags = tg46 A tags := by
  unfold fast46 tg46
  rw [packCoeffOK46]

end Erdos23Certificate90H8Core
