import Erdos23Certificate90H8CoreTree50RankW000
import Erdos23Certificate90H8CoreTree50RankW064
import Erdos23Certificate90H8CoreTree50RankW128
import Erdos23Certificate90H8CoreTree50RankW192
import Erdos23Certificate90H8CoreTree50RankW256
import Erdos23Certificate90H8CoreTree50RankW320
import Erdos23Certificate90H8CoreTree50RankW384
import Erdos23Certificate90H8CoreTree50RankW448
import Erdos23Certificate90H8CoreTree50RowW000
import Erdos23Certificate90H8CoreTree50RowW008
import Erdos23Certificate90H8CoreTree50RowW016
import Erdos23Certificate90H8CoreTree50RowW024
import Erdos23Certificate90H8CoreTree50RowW032
import Erdos23Certificate90H8CoreTree50RowW040
import Erdos23Certificate90H8CoreTree50RowW048
import Erdos23Certificate90H8CoreTree50RowW056
import Erdos23Certificate90H8CoreTree50Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK50 (i : Nat) (hi : i < 57) : treeRows50 i = (packed50[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck50 a = true) :
      treeRows50 a = (packed50[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow50_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 56
  have hJ : j < 1 := by dsimp [j] <;> omega
  have eq : j+56 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow50_56) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK50 (i : Nat) (hi : i < 512) : treeRanks50 i = (ranks50[i]?.getD 57) := by
  have expected (a : Nat) (ok : treeRankCheck50 a = true) :
      treeRanks50 a = (ranks50[a]?.getD 57) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow50_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow50_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK50 : treeCoeff50 = packCoeff50 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK50 treeRankOK50

theorem treeFastOK50 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast50 B tags = fast50 B tags := by
  unfold treeFast50 fast50
  rw [treeCoeffOK50]

end Erdos23Certificate90H8Core
