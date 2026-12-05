import Erdos23Certificate101To102H8CoreTree35RankW000
import Erdos23Certificate101To102H8CoreTree35RankW064
import Erdos23Certificate101To102H8CoreTree35RowW000
import Erdos23Certificate101To102H8CoreTree35RowW008
import Erdos23Certificate101To102H8CoreTree35RowW016
import Erdos23Certificate101To102H8CoreTree35Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK35 (i : Nat) (hi : i < 24) : treeRows35 i = (packed35[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck35 a = true) :
      treeRows35 a = (packed35[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow35_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow35_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 16
  have hJ : j < 8 := by dsimp [j] <;> omega
  have eq : j+16 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow35_16) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK35 (i : Nat) (hi : i < 128) : treeRanks35 i = (ranks35[i]?.getD 24) := by
  have expected (a : Nat) (ok : treeRankCheck35 a = true) :
      treeRanks35 a = (ranks35[a]?.getD 24) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow35_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow35_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK35 : treeCoeff35 = packCoeff35 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK35 treeRankOK35

theorem treeFastOK35 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast35 B tags = fast35 B tags := by
  unfold treeFast35 fast35
  rw [treeCoeffOK35]

end Erdos23Certificate101To102H8Core
