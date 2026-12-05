import Erdos23Certificate100H8SmallCoreTree11RankW000
import Erdos23Certificate100H8SmallCoreTree11RankW064
import Erdos23Certificate100H8SmallCoreTree11RankW128
import Erdos23Certificate100H8SmallCoreTree11RankW192
import Erdos23Certificate100H8SmallCoreTree11RankW256
import Erdos23Certificate100H8SmallCoreTree11RankW320
import Erdos23Certificate100H8SmallCoreTree11RankW384
import Erdos23Certificate100H8SmallCoreTree11RankW448
import Erdos23Certificate100H8SmallCoreTree11RowW000
import Erdos23Certificate100H8SmallCoreTree11RowW008
import Erdos23Certificate100H8SmallCoreTree11RowW016
import Erdos23Certificate100H8SmallCoreTree11RowW024
import Erdos23Certificate100H8SmallCoreTree11RowW032
import Erdos23Certificate100H8SmallCoreTree11RowW040
import Erdos23Certificate100H8SmallCoreTree11Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK11 (i : Nat) (hi : i < 46) : treeRows11 i = (packed11[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck11 a = true) :
      treeRows11 a = (packed11[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow11_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow11_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow11_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow11_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow11_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 40
  have hJ : j < 6 := by dsimp [j] <;> omega
  have eq : j+40 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow11_40) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK11 (i : Nat) (hi : i < 512) : treeRanks11 i = (ranks11[i]?.getD 46) := by
  have expected (a : Nat) (ok : treeRankCheck11 a = true) :
      treeRanks11 a = (ranks11[a]?.getD 46) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow11_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow11_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK11 : treeCoeff11 = packCoeff11 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK11 treeRankOK11

theorem treeFastOK11 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast11 B tags = fast11 B tags := by
  unfold treeFast11 fast11
  rw [treeCoeffOK11]

end Erdos23Certificate100H8SmallCore
