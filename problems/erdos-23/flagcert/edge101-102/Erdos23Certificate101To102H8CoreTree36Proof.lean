import Erdos23Certificate101To102H8CoreTree36RankW000
import Erdos23Certificate101To102H8CoreTree36RankW064
import Erdos23Certificate101To102H8CoreTree36RankW128
import Erdos23Certificate101To102H8CoreTree36RankW192
import Erdos23Certificate101To102H8CoreTree36RankW256
import Erdos23Certificate101To102H8CoreTree36RankW320
import Erdos23Certificate101To102H8CoreTree36RankW384
import Erdos23Certificate101To102H8CoreTree36RankW448
import Erdos23Certificate101To102H8CoreTree36RowW000
import Erdos23Certificate101To102H8CoreTree36RowW008
import Erdos23Certificate101To102H8CoreTree36RowW016
import Erdos23Certificate101To102H8CoreTree36RowW024
import Erdos23Certificate101To102H8CoreTree36RowW032
import Erdos23Certificate101To102H8CoreTree36RowW040
import Erdos23Certificate101To102H8CoreTree36RowW048
import Erdos23Certificate101To102H8CoreTree36RowW056
import Erdos23Certificate101To102H8CoreTree36Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK36 (i : Nat) (hi : i < 57) : treeRows36 i = (packed36[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck36 a = true) :
      treeRows36 a = (packed36[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow36_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 56
  have hJ : j < 1 := by dsimp [j] <;> omega
  have eq : j+56 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow36_56) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK36 (i : Nat) (hi : i < 512) : treeRanks36 i = (ranks36[i]?.getD 57) := by
  have expected (a : Nat) (ok : treeRankCheck36 a = true) :
      treeRanks36 a = (ranks36[a]?.getD 57) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow36_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow36_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK36 : treeCoeff36 = packCoeff36 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK36 treeRankOK36

theorem treeFastOK36 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast36 B tags = fast36 B tags := by
  unfold treeFast36 fast36
  rw [treeCoeffOK36]

end Erdos23Certificate101To102H8Core
