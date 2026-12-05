import Erdos23Certificate100H8SmallCorePack11Rows000
import Erdos23Certificate100H8SmallCorePack11Rows008
import Erdos23Certificate100H8SmallCorePack11Rows016
import Erdos23Certificate100H8SmallCorePack11Rows024
import Erdos23Certificate100H8SmallCorePack11Rows032
import Erdos23Certificate100H8SmallCorePack11Rows040

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK11 (i : Fin 46) : packed11[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 108) 46 vectors11 i.val +
      packRow ((2 : Int) ^ 108) (fun _ : Fin 46 => (103318819758969096786532972314624 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK11, biasOK11]
  have hi : i.val < 46 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK11_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK11_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK11_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK11_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK11_32 j
  let j : Fin 6 := ⟨i.val-40, by omega⟩
  have eq : j.val+40 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK11_40 j

theorem packCoeffOK11 : packCoeff11 = coefficient11 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 53128 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound11) sourceSized11 dotBound11 (by decide) rowOK11

theorem fastOK11 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast11 A tags = tg11 A tags := by
  unfold fast11 tg11
  rw [packCoeffOK11]

end Erdos23Certificate100H8SmallCore
