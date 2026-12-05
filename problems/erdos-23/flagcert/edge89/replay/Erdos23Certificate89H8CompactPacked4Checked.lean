import Erdos23Certificate89H8CompactPacked4Rows000
import Erdos23Certificate89H8CompactPacked4Rows006
import Erdos23Certificate89H8CompactPacked4Rows012
import Erdos23Certificate89H8CompactPacked4Rows018
import Erdos23Certificate89H8CompactPacked4Rows024
import Erdos23Certificate89H8CompactPacked4Rows030
import Erdos23Certificate89H8CompactPacked4Rows036
import Erdos23Certificate89H8CompactPacked4Rows042
import Erdos23Certificate89H8CompactPacked4Rows048
import Erdos23Certificate89H8CompactPacked4Rows054
import Erdos23Certificate89H8CompactPacked4Rows060
import Erdos23Certificate89H8CompactPacked4Rows066
import Erdos23Certificate89H8CompactPacked4Rows072
import Erdos23Certificate89H8CompactPacked4Rows078
import Erdos23Certificate89H8CompactPacked4Rows084
import Erdos23Certificate89H8CompactPacked4Rows090
import Erdos23Certificate89H8CompactPacked4Rows096
import Erdos23Certificate89H8CompactPacked4Rows102
import Erdos23Certificate89H8CompactPacked4Rows108
import Erdos23Certificate89H8CompactPacked4Rows114
import Erdos23Certificate89H8CompactPacked4Rows120
import Erdos23Certificate89H8CompactPacked4Rows126
import Erdos23Certificate89H8CompactPacked4Rows132
import Erdos23Certificate89H8CompactPacked4Rows138
import Erdos23Certificate89H8CompactPacked4Rows144
import Erdos23Certificate89H8CompactPacked4Rows150
import Erdos23Certificate89H8CompactPacked4Rows156
import Erdos23Certificate89H8CompactPacked4Rows162
import Erdos23Certificate89H8CompactPacked4Rows168
import Erdos23Certificate89H8CompactPacked4Rows174

namespace Erdos23Certificate89H8Core
open Erd23Core Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

private theorem rowSigned4 (i : Fin 177) : packed4[i.val]?.getD 0 =
    packedGramRow ((2 : Int)^83) 177 vectors4 i.val +
      packRow ((2 : Int)^83) (fun _ : Fin 177 => (2225647980828142815230748 : Int)) := by
  have scale : (2 : Int)^83 = radix4 := by decide +kernel
  rw [scale]
  change _ = packedGramRow radix4 177 Erdos23Certificate89H8Group4.vectors i.val + _
  rw [packedGramRow_eq_cached _ _ _ _ _ packedInputsOK4, bias4]
  change _ = packedGramRowCached vectors4 packedInputs4 i.val + _
  have hi : i.val < 177 := i.isLt
  by_cases high6 : i.val < 6
  · let j : Fin 6 := ⟨i.val-0, by omega⟩
    have eq : j.val+0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_0 j
  by_cases high12 : i.val < 12
  · let j : Fin 6 := ⟨i.val-6, by omega⟩
    have eq : j.val+6 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_6 j
  by_cases high18 : i.val < 18
  · let j : Fin 6 := ⟨i.val-12, by omega⟩
    have eq : j.val+12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_12 j
  by_cases high24 : i.val < 24
  · let j : Fin 6 := ⟨i.val-18, by omega⟩
    have eq : j.val+18 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_18 j
  by_cases high30 : i.val < 30
  · let j : Fin 6 := ⟨i.val-24, by omega⟩
    have eq : j.val+24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_24 j
  by_cases high36 : i.val < 36
  · let j : Fin 6 := ⟨i.val-30, by omega⟩
    have eq : j.val+30 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_30 j
  by_cases high42 : i.val < 42
  · let j : Fin 6 := ⟨i.val-36, by omega⟩
    have eq : j.val+36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_36 j
  by_cases high48 : i.val < 48
  · let j : Fin 6 := ⟨i.val-42, by omega⟩
    have eq : j.val+42 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_42 j
  by_cases high54 : i.val < 54
  · let j : Fin 6 := ⟨i.val-48, by omega⟩
    have eq : j.val+48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_48 j
  by_cases high60 : i.val < 60
  · let j : Fin 6 := ⟨i.val-54, by omega⟩
    have eq : j.val+54 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_54 j
  by_cases high66 : i.val < 66
  · let j : Fin 6 := ⟨i.val-60, by omega⟩
    have eq : j.val+60 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_60 j
  by_cases high72 : i.val < 72
  · let j : Fin 6 := ⟨i.val-66, by omega⟩
    have eq : j.val+66 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_66 j
  by_cases high78 : i.val < 78
  · let j : Fin 6 := ⟨i.val-72, by omega⟩
    have eq : j.val+72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_72 j
  by_cases high84 : i.val < 84
  · let j : Fin 6 := ⟨i.val-78, by omega⟩
    have eq : j.val+78 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_78 j
  by_cases high90 : i.val < 90
  · let j : Fin 6 := ⟨i.val-84, by omega⟩
    have eq : j.val+84 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_84 j
  by_cases high96 : i.val < 96
  · let j : Fin 6 := ⟨i.val-90, by omega⟩
    have eq : j.val+90 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_90 j
  by_cases high102 : i.val < 102
  · let j : Fin 6 := ⟨i.val-96, by omega⟩
    have eq : j.val+96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_96 j
  by_cases high108 : i.val < 108
  · let j : Fin 6 := ⟨i.val-102, by omega⟩
    have eq : j.val+102 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_102 j
  by_cases high114 : i.val < 114
  · let j : Fin 6 := ⟨i.val-108, by omega⟩
    have eq : j.val+108 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_108 j
  by_cases high120 : i.val < 120
  · let j : Fin 6 := ⟨i.val-114, by omega⟩
    have eq : j.val+114 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_114 j
  by_cases high126 : i.val < 126
  · let j : Fin 6 := ⟨i.val-120, by omega⟩
    have eq : j.val+120 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_120 j
  by_cases high132 : i.val < 132
  · let j : Fin 6 := ⟨i.val-126, by omega⟩
    have eq : j.val+126 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_126 j
  by_cases high138 : i.val < 138
  · let j : Fin 6 := ⟨i.val-132, by omega⟩
    have eq : j.val+132 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_132 j
  by_cases high144 : i.val < 144
  · let j : Fin 6 := ⟨i.val-138, by omega⟩
    have eq : j.val+138 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_138 j
  by_cases high150 : i.val < 150
  · let j : Fin 6 := ⟨i.val-144, by omega⟩
    have eq : j.val+144 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_144 j
  by_cases high156 : i.val < 156
  · let j : Fin 6 := ⟨i.val-150, by omega⟩
    have eq : j.val+150 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_150 j
  by_cases high162 : i.val < 162
  · let j : Fin 6 := ⟨i.val-156, by omega⟩
    have eq : j.val+156 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_156 j
  by_cases high168 : i.val < 168
  · let j : Fin 6 := ⟨i.val-162, by omega⟩
    have eq : j.val+162 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_162 j
  by_cases high174 : i.val < 174
  · let j : Fin 6 := ⟨i.val-168, by omega⟩
    have eq : j.val+168 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using signedRows4_168 j
  let j : Fin 3 := ⟨i.val-174, by omega⟩
  have eq : j.val+174 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using signedRows4_174 j

theorem packedCoef4_ok : packedCoef4 = denseCoefficient 512 177 vectors4 ranks4 := by
  exact signedPackedCoefficient_eq _ _ _ _ _ _ _ 63906 (by decide)
    (gramVectorBounds_spec _ _ _ digitBound4) vectorLength4 dotBound4 (by decide) rowSigned4

theorem fastPacked4_eq (A : Matrix 8) (ts : List (RootTag 8)) :
    fastPacked4 A ts = tg4 A ts := by
  unfold fastPacked4 tg4
  rw [packedCoef4_ok]

end Erdos23Certificate89H8Core


