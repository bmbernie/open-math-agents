import Erdos23Certificate100H8SmallCoreTree1RankW000
import Erdos23Certificate100H8SmallCoreTree1RankW064
import Erdos23Certificate100H8SmallCoreTree1RowW000
import Erdos23Certificate100H8SmallCoreTree1RowW008
import Erdos23Certificate100H8SmallCoreTree1RowW016
import Erdos23Certificate100H8SmallCoreTree1RowW024
import Erdos23Certificate100H8SmallCoreTree1RowW032
import Erdos23Certificate100H8SmallCoreTree1RowW040
import Erdos23Certificate100H8SmallCoreTree1RowW048
import Erdos23Certificate100H8SmallCoreTree1Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK1 (i : Nat) (hi : i < 50) : treeRows1 i = (packed1[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck1 a = true) :
      treeRows1 a = (packed1[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow1_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 48
  have hJ : j < 2 := by dsimp [j] <;> omega
  have eq : j+48 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow1_48) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK1 (i : Nat) (hi : i < 128) : treeRanks1 i = (ranks1[i]?.getD 50) := by
  have expected (a : Nat) (ok : treeRankCheck1 a = true) :
      treeRanks1 a = (ranks1[a]?.getD 50) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow1_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow1_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK1 : treeCoeff1 = packCoeff1 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK1 treeRankOK1

theorem treeFastOK1 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast1 B tags = fast1 B tags := by
  unfold treeFast1 fast1
  rw [treeCoeffOK1]

end Erdos23Certificate100H8SmallCore
