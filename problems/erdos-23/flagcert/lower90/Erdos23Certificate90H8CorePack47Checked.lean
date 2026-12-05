import Erdos23Certificate90H8CorePack47Rows000
import Erdos23Certificate90H8CorePack47Rows008
import Erdos23Certificate90H8CorePack47Rows016
import Erdos23Certificate90H8CorePack47Rows024
import Erdos23Certificate90H8CorePack47Rows032
import Erdos23Certificate90H8CorePack47Rows040
import Erdos23Certificate90H8CorePack47Rows048
import Erdos23Certificate90H8CorePack47Rows056
import Erdos23Certificate90H8CorePack47Rows064

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK47 (i : Fin 67) : packed47[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 100) 67 vectors47 i.val +
      packRow ((2 : Int) ^ 100) (fun _ : Fin 67 => (329100547142341215367055576064 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK47, biasOK47]
  have hi : i.val < 67 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK47_56 j
  let j : Fin 3 := ⟨i.val-64, by omega⟩
  have eq : j.val+64 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK47_64 j

theorem packCoeffOK47 : packCoeff47 = coefficient47 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 57466 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound47) sourceSized47 dotBound47 (by decide) rowOK47

theorem fastOK47 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast47 A tags = tg47 A tags := by
  unfold fast47 tg47
  rw [packCoeffOK47]

end Erdos23Certificate90H8Core
