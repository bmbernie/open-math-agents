import Erdos23Certificate90H8CoreTree49RankW000
import Erdos23Certificate90H8CoreTree49RankW064
import Erdos23Certificate90H8CoreTree49RankW128
import Erdos23Certificate90H8CoreTree49RankW192
import Erdos23Certificate90H8CoreTree49RankW256
import Erdos23Certificate90H8CoreTree49RankW320
import Erdos23Certificate90H8CoreTree49RankW384
import Erdos23Certificate90H8CoreTree49RankW448
import Erdos23Certificate90H8CoreTree49RowW000
import Erdos23Certificate90H8CoreTree49RowW008
import Erdos23Certificate90H8CoreTree49RowW016
import Erdos23Certificate90H8CoreTree49RowW024
import Erdos23Certificate90H8CoreTree49RowW032
import Erdos23Certificate90H8CoreTree49RowW040
import Erdos23Certificate90H8CoreTree49RowW048
import Erdos23Certificate90H8CoreTree49RowW056
import Erdos23Certificate90H8CoreTree49RowW064
import Erdos23Certificate90H8CoreTree49RowW072
import Erdos23Certificate90H8CoreTree49RowW080
import Erdos23Certificate90H8CoreTree49RowW088
import Erdos23Certificate90H8CoreTree49RowW096
import Erdos23Certificate90H8CoreTree49RowW104
import Erdos23Certificate90H8CoreTree49Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK49 (i : Nat) (hi : i < 110) : treeRows49 i = (packed49[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck49 a = true) :
      treeRows49 a = (packed49[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h64 : i < 64
  · let j := i - 56
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+56 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_56) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h72 : i < 72
  · let j := i - 64
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h80 : i < 80
  · let j := i - 72
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+72 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_72) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h88 : i < 88
  · let j := i - 80
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+80 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_80) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h96 : i < 96
  · let j := i - 88
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+88 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_88) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h104 : i < 104
  · let j := i - 96
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+96 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow49_96) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 104
  have hJ : j < 6 := by dsimp [j] <;> omega
  have eq : j+104 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow49_104) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK49 (i : Nat) (hi : i < 512) : treeRanks49 i = (ranks49[i]?.getD 110) := by
  have expected (a : Nat) (ok : treeRankCheck49 a = true) :
      treeRanks49 a = (ranks49[a]?.getD 110) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow49_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow49_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK49 : treeCoeff49 = packCoeff49 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK49 treeRankOK49

theorem treeFastOK49 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast49 B tags = fast49 B tags := by
  unfold treeFast49 fast49
  rw [treeCoeffOK49]

end Erdos23Certificate90H8Core
