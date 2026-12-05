import Erdos23Certificate90H8CorePack50Rows000
import Erdos23Certificate90H8CorePack50Rows008
import Erdos23Certificate90H8CorePack50Rows016
import Erdos23Certificate90H8CorePack50Rows024
import Erdos23Certificate90H8CorePack50Rows032
import Erdos23Certificate90H8CorePack50Rows040
import Erdos23Certificate90H8CorePack50Rows048
import Erdos23Certificate90H8CorePack50Rows056

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK50 (i : Fin 57) : packed50[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 101) 57 vectors50 i.val +
      packRow ((2 : Int) ^ 101) (fun _ : Fin 57 => (1178325010504853740012371074880 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK50, biasOK50]
  have hi : i.val < 57 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK50_48 j
  let j : Fin 1 := ⟨i.val-56, by omega⟩
  have eq : j.val+56 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK50_56 j

theorem packCoeffOK50 : packCoeff50 = coefficient50 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 51569 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound50) sourceSized50 dotBound50 (by decide) rowOK50

theorem fastOK50 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast50 A tags = tg50 A tags := by
  unfold fast50 tg50
  rw [packCoeffOK50]

end Erdos23Certificate90H8Core
