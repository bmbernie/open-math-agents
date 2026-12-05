import Erdos23Certificate100H8SmallCorePack3Rows000
import Erdos23Certificate100H8SmallCorePack3Rows008
import Erdos23Certificate100H8SmallCorePack3Rows016

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK3 (i : Fin 24) : packed3[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 104) 24 vectors3 i.val +
      packRow ((2 : Int) ^ 104) (fun _ : Fin 24 => (8933260527119344492738347724800 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK3, biasOK3]
  have hi : i.val < 24 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK3_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK3_8 j
  let j : Fin 8 := ⟨i.val-16, by omega⟩
  have eq : j.val+16 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK3_16 j

theorem packCoeffOK3 : packCoeff3 = coefficient3 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 46168 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound3) sourceSized3 dotBound3 (by decide) rowOK3

theorem fastOK3 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast3 A tags = tg3 A tags := by
  unfold fast3 tg3
  rw [packCoeffOK3]

end Erdos23Certificate100H8SmallCore
