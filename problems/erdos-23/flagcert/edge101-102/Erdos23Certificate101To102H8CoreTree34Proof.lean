import Erdos23Certificate101To102H8CoreTree34RankW000
import Erdos23Certificate101To102H8CoreTree34RankW064
import Erdos23Certificate101To102H8CoreTree34RowW000
import Erdos23Certificate101To102H8CoreTree34RowW008
import Erdos23Certificate101To102H8CoreTree34RowW016
import Erdos23Certificate101To102H8CoreTree34RowW024
import Erdos23Certificate101To102H8CoreTree34Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK34 (i : Nat) (hi : i < 32) : treeRows34 i = (packed34[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck34 a = true) :
      treeRows34 a = (packed34[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow34_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow34_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow34_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 24
  have hJ : j < 8 := by dsimp [j] <;> omega
  have eq : j+24 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow34_24) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK34 (i : Nat) (hi : i < 128) : treeRanks34 i = (ranks34[i]?.getD 32) := by
  have expected (a : Nat) (ok : treeRankCheck34 a = true) :
      treeRanks34 a = (ranks34[a]?.getD 32) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow34_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow34_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK34 : treeCoeff34 = packCoeff34 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK34 treeRankOK34

theorem treeFastOK34 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast34 B tags = fast34 B tags := by
  unfold treeFast34 fast34
  rw [treeCoeffOK34]

end Erdos23Certificate101To102H8Core
