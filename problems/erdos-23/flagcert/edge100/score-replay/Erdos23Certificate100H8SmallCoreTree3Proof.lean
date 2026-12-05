import Erdos23Certificate100H8SmallCoreTree3RankW000
import Erdos23Certificate100H8SmallCoreTree3RankW064
import Erdos23Certificate100H8SmallCoreTree3RowW000
import Erdos23Certificate100H8SmallCoreTree3RowW008
import Erdos23Certificate100H8SmallCoreTree3RowW016
import Erdos23Certificate100H8SmallCoreTree3Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK3 (i : Nat) (hi : i < 24) : treeRows3 i = (packed3[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck3 a = true) :
      treeRows3 a = (packed3[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow3_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow3_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 16
  have hJ : j < 8 := by dsimp [j] <;> omega
  have eq : j+16 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow3_16) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK3 (i : Nat) (hi : i < 128) : treeRanks3 i = (ranks3[i]?.getD 24) := by
  have expected (a : Nat) (ok : treeRankCheck3 a = true) :
      treeRanks3 a = (ranks3[a]?.getD 24) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow3_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow3_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK3 : treeCoeff3 = packCoeff3 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK3 treeRankOK3

theorem treeFastOK3 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast3 B tags = fast3 B tags := by
  unfold treeFast3 fast3
  rw [treeCoeffOK3]

end Erdos23Certificate100H8SmallCore
