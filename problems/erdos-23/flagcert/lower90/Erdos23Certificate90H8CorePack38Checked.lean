import Erdos23Certificate90H8CorePack38Rows000
import Erdos23Certificate90H8CorePack38Rows008
import Erdos23Certificate90H8CorePack38Rows016
import Erdos23Certificate90H8CorePack38Rows024
import Erdos23Certificate90H8CorePack38Rows032
import Erdos23Certificate90H8CorePack38Rows040

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

private theorem rowOK38 (i : Fin 46) : packed38[i.val]?.getD 0 =
    packedGramRow ((2 : Int) ^ 100) 46 vectors38 i.val +
      packRow ((2 : Int) ^ 100) (fun _ : Fin 46 => (618716761833552226523627021040 : Int)) := by
  rw [packedGramRow_eq_cached _ _ _ _ _ inputOK38, biasOK38]
  have hi : i.val < 46 := i.isLt
  by_cases h8 : i.val < 8
  · let j : Fin 8 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK38_0 j
  by_cases h16 : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have eq : j.val+8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK38_8 j
  by_cases h24 : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have eq : j.val+16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK38_16 j
  by_cases h32 : i.val < 32
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK38_24 j
  by_cases h40 : i.val < 40
  · let j : Fin 8 := ⟨i.val-32, by omega⟩
    have eq : j.val+32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using rowOK38_32 j
  let j : Fin 6 := ⟨i.val-40, by omega⟩
  have eq : j.val+40 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using rowOK38_40 j

theorem packCoeffOK38 : packCoeff38 = coefficient38 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 56051 (by decide)
    (gramVectorBounds_spec _ _ _ sourceBound38) sourceSized38 dotBound38 (by decide) rowOK38

theorem fastOK38 (A : Erd23Core.Matrix 8) (tags : List (Erd23Core.RootTag 8)) :
    fast38 A tags = tg38 A tags := by
  unfold fast38 tg38
  rw [packCoeffOK38]

end Erdos23Certificate90H8Core
