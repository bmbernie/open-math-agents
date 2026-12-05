import Erdos23Certificate100H8SmallCoreTree10RankW000
import Erdos23Certificate100H8SmallCoreTree10RankW064
import Erdos23Certificate100H8SmallCoreTree10RankW128
import Erdos23Certificate100H8SmallCoreTree10RankW192
import Erdos23Certificate100H8SmallCoreTree10RankW256
import Erdos23Certificate100H8SmallCoreTree10RankW320
import Erdos23Certificate100H8SmallCoreTree10RankW384
import Erdos23Certificate100H8SmallCoreTree10RankW448
import Erdos23Certificate100H8SmallCoreTree10RowW000
import Erdos23Certificate100H8SmallCoreTree10RowW008
import Erdos23Certificate100H8SmallCoreTree10RowW016
import Erdos23Certificate100H8SmallCoreTree10RowW024
import Erdos23Certificate100H8SmallCoreTree10RowW032
import Erdos23Certificate100H8SmallCoreTree10RowW040
import Erdos23Certificate100H8SmallCoreTree10RowW048
import Erdos23Certificate100H8SmallCoreTree10RowW056
import Erdos23Certificate100H8SmallCoreTree10Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK10 (i : Nat) (hi : i < 57) : treeRows10 i = (packed10[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck10 a = true) :
      treeRows10 a = (packed10[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow10_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 56
  have hJ : j < 1 := by dsimp [j] <;> omega
  have eq : j+56 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow10_56) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK10 (i : Nat) (hi : i < 512) : treeRanks10 i = (ranks10[i]?.getD 57) := by
  have expected (a : Nat) (ok : treeRankCheck10 a = true) :
      treeRanks10 a = (ranks10[a]?.getD 57) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow10_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow10_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK10 : treeCoeff10 = packCoeff10 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK10 treeRankOK10

theorem treeFastOK10 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast10 B tags = fast10 B tags := by
  unfold treeFast10 fast10
  rw [treeCoeffOK10]

end Erdos23Certificate100H8SmallCore
