import Erdos23Certificate90H8CoreTree47RankW000
import Erdos23Certificate90H8CoreTree47RankW064
import Erdos23Certificate90H8CoreTree47RankW128
import Erdos23Certificate90H8CoreTree47RankW192
import Erdos23Certificate90H8CoreTree47RankW256
import Erdos23Certificate90H8CoreTree47RankW320
import Erdos23Certificate90H8CoreTree47RankW384
import Erdos23Certificate90H8CoreTree47RankW448
import Erdos23Certificate90H8CoreTree47RowW000
import Erdos23Certificate90H8CoreTree47RowW008
import Erdos23Certificate90H8CoreTree47RowW016
import Erdos23Certificate90H8CoreTree47RowW024
import Erdos23Certificate90H8CoreTree47RowW032
import Erdos23Certificate90H8CoreTree47RowW040
import Erdos23Certificate90H8CoreTree47RowW048
import Erdos23Certificate90H8CoreTree47RowW056
import Erdos23Certificate90H8CoreTree47RowW064
import Erdos23Certificate90H8CoreTree47Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK47 (i : Nat) (hi : i < 67) : treeRows47 i = (packed47[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck47 a = true) :
      treeRows47 a = (packed47[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h64 : i < 64
  · let j := i - 56
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+56 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow47_56) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 3 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow47_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK47 (i : Nat) (hi : i < 512) : treeRanks47 i = (ranks47[i]?.getD 67) := by
  have expected (a : Nat) (ok : treeRankCheck47 a = true) :
      treeRanks47 a = (ranks47[a]?.getD 67) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow47_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow47_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK47 : treeCoeff47 = packCoeff47 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK47 treeRankOK47

theorem treeFastOK47 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast47 B tags = fast47 B tags := by
  unfold treeFast47 fast47
  rw [treeCoeffOK47]

end Erdos23Certificate90H8Core
