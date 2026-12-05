import Erdos23Certificate101To102H8Group33Prepared000
import Erdos23Certificate101To102H8Group33Prepared002
import Erdos23Certificate101To102H8Group33Prepared004
import Erdos23Certificate101To102H8Group33Prepared006
import Erdos23Certificate101To102H8Group33Prepared008
import Erdos23Certificate101To102H8Group33Prepared010
import Erdos23Certificate101To102H8Group33Prepared012
import Erdos23Certificate101To102H8Group33Prepared014
import Erdos23Certificate101To102H8Group33Prepared016
import Erdos23Certificate101To102H8Group33Prepared018
import Erdos23Certificate101To102H8Group33Prepared020
import Erdos23Certificate101To102H8Group33Prepared022
import Erdos23Certificate101To102H8Group33Prepared024
import Erdos23Certificate101To102H8Group33Prepared026
import Erdos23Certificate101To102H8Group33Prepared028
import Erdos23Certificate101To102H8Group33Prepared030
import Erdos23Certificate101To102H8Group33Prepared032
import Erdos23Certificate101To102H8Group33Prepared034
import Erdos23Certificate101To102H8Group33Prepared036
import Erdos23Certificate101To102H8Group33Prepared038
import Erdos23Certificate101To102H8Group33Prepared040
import Erdos23Certificate101To102H8Group33Prepared042
import Erdos23Certificate101To102H8Group33Prepared044
import Erdos23Certificate101To102H8Group33Prepared046
import Erdos23Certificate101To102H8Group33Prepared048
import Erdos23Certificate101To102H8Group33Prepared050
import Erdos23Certificate101To102H8Group33Prepared052

namespace Erdos23Certificate101To102H8Group33
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 20000

set_option linter.all false

private theorem prepareSlices : rowSlices.map (prepareVectors codes) = vectorSlices := by
  unfold rowSlices vectorSlices
  simp only [List.map_cons, List.map_nil, ← partOK0, ← partOK2, ← partOK4, ← partOK6, ← partOK8, ← partOK10, ← partOK12, ← partOK14, ← partOK16, ← partOK18, ← partOK20, ← partOK22, ← partOK24, ← partOK26, ← partOK28, ← partOK30, ← partOK32, ← partOK34, ← partOK36, ← partOK38, ← partOK40, ← partOK42, ← partOK44, ← partOK46, ← partOK48, ← partOK50, ← partOK52]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  rw [vectors, ← prepareSlices, rows]
  exact List.map_flatten.symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  intro row member entry inRow
  rw [rows] at member
  obtain ⟨slice, member, belongs⟩ := List.mem_flatten.mp member
  simp only [rowSlices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h0 | h2 | h4 | h6 | h8 | h10 | h12 | h14 | h16 | h18 | h20 | h22 | h24 | h26 | h28 | h30 | h32 | h34 | h36 | h38 | h40 | h42 | h44 | h46 | h48 | h50 | h52
  · exact partCoverage0 row (h0 ▸ belongs) entry inRow
  · exact partCoverage2 row (h2 ▸ belongs) entry inRow
  · exact partCoverage4 row (h4 ▸ belongs) entry inRow
  · exact partCoverage6 row (h6 ▸ belongs) entry inRow
  · exact partCoverage8 row (h8 ▸ belongs) entry inRow
  · exact partCoverage10 row (h10 ▸ belongs) entry inRow
  · exact partCoverage12 row (h12 ▸ belongs) entry inRow
  · exact partCoverage14 row (h14 ▸ belongs) entry inRow
  · exact partCoverage16 row (h16 ▸ belongs) entry inRow
  · exact partCoverage18 row (h18 ▸ belongs) entry inRow
  · exact partCoverage20 row (h20 ▸ belongs) entry inRow
  · exact partCoverage22 row (h22 ▸ belongs) entry inRow
  · exact partCoverage24 row (h24 ▸ belongs) entry inRow
  · exact partCoverage26 row (h26 ▸ belongs) entry inRow
  · exact partCoverage28 row (h28 ▸ belongs) entry inRow
  · exact partCoverage30 row (h30 ▸ belongs) entry inRow
  · exact partCoverage32 row (h32 ▸ belongs) entry inRow
  · exact partCoverage34 row (h34 ▸ belongs) entry inRow
  · exact partCoverage36 row (h36 ▸ belongs) entry inRow
  · exact partCoverage38 row (h38 ▸ belongs) entry inRow
  · exact partCoverage40 row (h40 ▸ belongs) entry inRow
  · exact partCoverage42 row (h42 ▸ belongs) entry inRow
  · exact partCoverage44 row (h44 ▸ belongs) entry inRow
  · exact partCoverage46 row (h46 ▸ belongs) entry inRow
  · exact partCoverage48 row (h48 ▸ belongs) entry inRow
  · exact partCoverage50 row (h50 ▸ belongs) entry inRow
  · exact partCoverage52 row (h52 ▸ belongs) entry inRow

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankSourceWindow36 :
    checkIndexWindow (checkRankSource 512 codes ranks) 36 36 = true := by decide +kernel

private theorem rankSourceWindow72 :
    checkIndexWindow (checkRankSource 512 codes ranks) 72 36 = true := by decide +kernel

private theorem rankSourceWindow108 :
    checkIndexWindow (checkRankSource 512 codes ranks) 108 2 = true := by decide +kernel

private theorem rankTargetWindow0 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankTargetWindow36 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 36 36 = true := by decide +kernel

private theorem rankTargetWindow72 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 72 36 = true := by decide +kernel

private theorem rankTargetWindow108 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 108 36 = true := by decide +kernel

private theorem rankTargetWindow144 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 144 36 = true := by decide +kernel

private theorem rankTargetWindow180 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 180 36 = true := by decide +kernel

private theorem rankTargetWindow216 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 216 36 = true := by decide +kernel

private theorem rankTargetWindow252 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 252 36 = true := by decide +kernel

private theorem rankTargetWindow288 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 288 36 = true := by decide +kernel

private theorem rankTargetWindow324 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 324 36 = true := by decide +kernel

private theorem rankTargetWindow360 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 360 36 = true := by decide +kernel

private theorem rankTargetWindow396 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 396 36 = true := by decide +kernel

private theorem rankTargetWindow432 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 432 36 = true := by decide +kernel

private theorem rankTargetWindow468 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 468 36 = true := by decide +kernel

private theorem rankTargetWindow504 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 504 8 = true := by decide +kernel

private theorem rankOK : checkCodeRanks 512 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 110 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 36 rankSourceWindow0 (by omega) (by omega)
    by_cases inWindow36 : i < 72
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 36 36 rankSourceWindow36 (by omega) (by omega)
    by_cases inWindow72 : i < 108
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 72 36 rankSourceWindow72 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 108 2 rankSourceWindow108 (by omega) (by omega)
  · intro i hi
    change i < 512 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 0 36 rankTargetWindow0 (by omega) (by omega)
    by_cases inWindow36 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 36 36 rankTargetWindow36 (by omega) (by omega)
    by_cases inWindow72 : i < 108
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 72 36 rankTargetWindow72 (by omega) (by omega)
    by_cases inWindow108 : i < 144
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 108 36 rankTargetWindow108 (by omega) (by omega)
    by_cases inWindow144 : i < 180
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 144 36 rankTargetWindow144 (by omega) (by omega)
    by_cases inWindow180 : i < 216
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 180 36 rankTargetWindow180 (by omega) (by omega)
    by_cases inWindow216 : i < 252
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 216 36 rankTargetWindow216 (by omega) (by omega)
    by_cases inWindow252 : i < 288
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 252 36 rankTargetWindow252 (by omega) (by omega)
    by_cases inWindow288 : i < 324
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 288 36 rankTargetWindow288 (by omega) (by omega)
    by_cases inWindow324 : i < 360
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 324 36 rankTargetWindow324 (by omega) (by omega)
    by_cases inWindow360 : i < 396
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 360 36 rankTargetWindow360 (by omega) (by omega)
    by_cases inWindow396 : i < 432
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 396 36 rankTargetWindow396 (by omega) (by omega)
    by_cases inWindow432 : i < 468
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 432 36 rankTargetWindow432 (by omega) (by omega)
    by_cases inWindow468 : i < 504
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 468 36 rankTargetWindow468 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 504 8 rankTargetWindow504 (by omega) (by omega)

theorem ranksCorrect (i : Fin 512) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq 512 codes ranks rankOK i

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x1
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate101To102H8Group33
