import Erdos23Certificate90H8CorePack41Rows000
import Erdos23Certificate90H8CorePack41Rows008
import Erdos23Certificate90H8CorePack41Rows016
import Erdos23Certificate90H8CorePack41Rows024
import Erdos23Certificate90H8CorePack41Rows032
import Erdos23Certificate90H8CorePack41Rows040
import Erdos23Certificate90H8CorePack41Rows048
import Erdos23Certificate90H8CorePack41Rows056
import Erdos23Certificate90H8CorePack41Rows064

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK41 (i : Fin 70) : packed41[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 101) 70 vectors41 i.val +
      packRow ((2 : Int) ^ 101) (fun _ : Fin 70 => (1059405810464593004509398061056 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK41, biasOK41]
  have hi : i.val < 70 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_32 j
  by_cases h48 : i.val < 48
  · let j : Fin 8 := ⟨i.val-40, by omega⟩
    have eq : j.val+40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_40 j
  by_cases h56 : i.val < 56
  · let j : Fin 8 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_48 j
  by_cases h64 : i.val < 64
  · let j : Fin 8 := ⟨i.val-56, by omega⟩
    have eq : j.val+56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK41_56 j
  let j : Fin 6 := ⟨i.val-64, by omega⟩
  have eq : j.val+64 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK41_64 j

theorem packCoeffOK41 : packCoeff41 = coefficient41 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 61552 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound41) sourceSized41 dotBound41 (by decide) rowOK41

theorem fastOK41 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast41 A tags = tg41 A tags := by
  unfold fast41 tg41
  rw [packCoeffOK41]

end Erdos23Certificate90H8Core
