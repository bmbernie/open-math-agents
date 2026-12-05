import Erdos23Certificate100H8SmallCoreTree6RankW000
import Erdos23Certificate100H8SmallCoreTree6RankW064
import Erdos23Certificate100H8SmallCoreTree6RankW128
import Erdos23Certificate100H8SmallCoreTree6RankW192
import Erdos23Certificate100H8SmallCoreTree6RankW256
import Erdos23Certificate100H8SmallCoreTree6RankW320
import Erdos23Certificate100H8SmallCoreTree6RankW384
import Erdos23Certificate100H8SmallCoreTree6RankW448
import Erdos23Certificate100H8SmallCoreTree6RowW000
import Erdos23Certificate100H8SmallCoreTree6RowW008
import Erdos23Certificate100H8SmallCoreTree6RowW016
import Erdos23Certificate100H8SmallCoreTree6RowW024
import Erdos23Certificate100H8SmallCoreTree6RowW032
import Erdos23Certificate100H8SmallCoreTree6RowW040
import Erdos23Certificate100H8SmallCoreTree6RowW048
import Erdos23Certificate100H8SmallCoreTree6RowW056
import Erdos23Certificate100H8SmallCoreTree6RowW064
import Erdos23Certificate100H8SmallCoreTree6RowW072
import Erdos23Certificate100H8SmallCoreTree6RowW080
import Erdos23Certificate100H8SmallCoreTree6RowW088
import Erdos23Certificate100H8SmallCoreTree6RowW096
import Erdos23Certificate100H8SmallCoreTree6RowW104
import Erdos23Certificate100H8SmallCoreTree6Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK6 (i : Nat) (hi : i < 110) : treeRows6 i = (packed6[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck6 a = true) :
      treeRows6 a = (packed6[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h64 : i < 64
  · let j := i - 56
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+56 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_56) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h72 : i < 72
  · let j := i - 64
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h80 : i < 80
  · let j := i - 72
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+72 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_72) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h88 : i < 88
  · let j := i - 80
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+80 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_80) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h96 : i < 96
  · let j := i - 88
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+88 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_88) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h104 : i < 104
  · let j := i - 96
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+96 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow6_96) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 104
  have hJ : j < 6 := by dsimp [j] <;> omega
  have eq : j+104 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow6_104) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK6 (i : Nat) (hi : i < 512) : treeRanks6 i = (ranks6[i]?.getD 110) := by
  have expected (a : Nat) (ok : treeRankCheck6 a = true) :
      treeRanks6 a = (ranks6[a]?.getD 110) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow6_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow6_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK6 : treeCoeff6 = packCoeff6 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK6 treeRankOK6

theorem treeFastOK6 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast6 B tags = fast6 B tags := by
  unfold treeFast6 fast6
  rw [treeCoeffOK6]

end Erdos23Certificate100H8SmallCore
