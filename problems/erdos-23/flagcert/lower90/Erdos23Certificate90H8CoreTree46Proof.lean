import Erdos23Certificate90H8CoreTree46RankW000
import Erdos23Certificate90H8CoreTree46RankW064
import Erdos23Certificate90H8CoreTree46RankW128
import Erdos23Certificate90H8CoreTree46RankW192
import Erdos23Certificate90H8CoreTree46RankW256
import Erdos23Certificate90H8CoreTree46RankW320
import Erdos23Certificate90H8CoreTree46RankW384
import Erdos23Certificate90H8CoreTree46RankW448
import Erdos23Certificate90H8CoreTree46RowW000
import Erdos23Certificate90H8CoreTree46RowW008
import Erdos23Certificate90H8CoreTree46RowW016
import Erdos23Certificate90H8CoreTree46RowW024
import Erdos23Certificate90H8CoreTree46RowW032
import Erdos23Certificate90H8CoreTree46RowW040
import Erdos23Certificate90H8CoreTree46RowW048
import Erdos23Certificate90H8CoreTree46RowW056
import Erdos23Certificate90H8CoreTree46RowW064
import Erdos23Certificate90H8CoreTree46RowW072
import Erdos23Certificate90H8CoreTree46RowW080
import Erdos23Certificate90H8CoreTree46Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK46 (i : Nat) (hi : i < 81) : treeRows46 i = (packed46[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck46 a = true) :
      treeRows46 a = (packed46[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h64 : i < 64
  · let j := i - 56
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+56 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_56) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h72 : i < 72
  · let j := i - 64
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h80 : i < 80
  · let j := i - 72
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+72 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow46_72) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 80
  have hJ : j < 1 := by dsimp [j] <;> omega
  have eq : j+80 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow46_80) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK46 (i : Nat) (hi : i < 512) : treeRanks46 i = (ranks46[i]?.getD 81) := by
  have expected (a : Nat) (ok : treeRankCheck46 a = true) :
      treeRanks46 a = (ranks46[a]?.getD 81) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow46_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow46_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK46 : treeCoeff46 = packCoeff46 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK46 treeRankOK46

theorem treeFastOK46 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast46 B tags = fast46 B tags := by
  unfold treeFast46 fast46
  rw [treeCoeffOK46]

end Erdos23Certificate90H8Core
