import Erdos23Certificate101To102H8CorePack34Rows000
import Erdos23Certificate101To102H8CorePack34Rows008
import Erdos23Certificate101To102H8CorePack34Rows016
import Erdos23Certificate101To102H8CorePack34Rows024

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK34 (i : Fin 32) : packed34[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 93) 32 vectors34 i.val +
      packRow ((2 : Int) ^ 93) (fun _ : Fin 32 => (3805338592060173508477920000 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK34, biasOK34]
  have hi : i.val < 32 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK34_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK34_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK34_16 j
  let j : Fin 8 := ⟨i.val-24, by omega⟩
  have eq : j.val+24 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK34_24 j

theorem packCoeffOK34 : packCoeff34 = coefficient34 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 49745 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound34) sourceSized34 dotBound34 (by decide) rowOK34

theorem fastOK34 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast34 A tags = tg34 A tags := by
  unfold fast34 tg34
  rw [packCoeffOK34]

end Erdos23Certificate101To102H8Core
