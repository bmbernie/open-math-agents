import Erdos23Certificate90H8CorePack48Rows000
import Erdos23Certificate90H8CorePack48Rows008

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK48 (i : Fin 12) : packed48[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 96) 12 vectors48 i.val +
      packRow ((2 : Int) ^ 96) (fun _ : Fin 12 => (20901595773437892002593684800 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK48, biasOK48]
  have hi : i.val < 12 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK48_0 j
  let j : Fin 4 := ⟨i.val-8, by omega⟩
  have eq : j.val+8 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK48_8 j

theorem packCoeffOK48 : packCoeff48 = coefficient48 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 63391 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound48) sourceSized48 dotBound48 (by decide) rowOK48

theorem fastOK48 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast48 A tags = tg48 A tags := by
  unfold fast48 tg48
  rw [packCoeffOK48]

end Erdos23Certificate90H8Core
