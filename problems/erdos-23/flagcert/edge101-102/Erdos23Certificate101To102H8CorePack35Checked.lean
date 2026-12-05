import Erdos23Certificate101To102H8CorePack35Rows000
import Erdos23Certificate101To102H8CorePack35Rows008
import Erdos23Certificate101To102H8CorePack35Rows016

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK35 (i : Fin 24) : packed35[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 91) 24 vectors35 i.val +
      packRow ((2 : Int) ^ 91) (fun _ : Fin 24 => (638021776652175928029696000 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK35, biasOK35]
  have hi : i.val < 24 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK35_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK35_8 j
  let j : Fin 8 := ⟨i.val-16, by omega⟩
  have eq : j.val+16 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK35_16 j

theorem packCoeffOK35 : packCoeff35 = coefficient35 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 44856 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound35) sourceSized35 dotBound35 (by decide) rowOK35

theorem fastOK35 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast35 A tags = tg35 A tags := by
  unfold fast35 tg35
  rw [packCoeffOK35]

end Erdos23Certificate101To102H8Core
