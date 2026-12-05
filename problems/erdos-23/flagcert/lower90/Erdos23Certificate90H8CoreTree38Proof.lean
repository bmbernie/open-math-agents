import Erdos23Certificate90H8CoreTree38RankW000
import Erdos23Certificate90H8CoreTree38RankW064
import Erdos23Certificate90H8CoreTree38RankW128
import Erdos23Certificate90H8CoreTree38RankW192
import Erdos23Certificate90H8CoreTree38RankW256
import Erdos23Certificate90H8CoreTree38RankW320
import Erdos23Certificate90H8CoreTree38RankW384
import Erdos23Certificate90H8CoreTree38RankW448
import Erdos23Certificate90H8CoreTree38RowW000
import Erdos23Certificate90H8CoreTree38RowW008
import Erdos23Certificate90H8CoreTree38RowW016
import Erdos23Certificate90H8CoreTree38RowW024
import Erdos23Certificate90H8CoreTree38RowW032
import Erdos23Certificate90H8CoreTree38RowW040
import Erdos23Certificate90H8CoreTree38Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK38 (i : Nat) (hi : i < 46) : treeRows38 i = (packed38[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck38 a = true) :
      treeRows38 a = (packed38[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow38_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow38_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow38_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow38_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow38_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 40
  have hJ : j < 6 := by dsimp [j] <;> omega
  have eq : j+40 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow38_40) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK38 (i : Nat) (hi : i < 512) : treeRanks38 i = (ranks38[i]?.getD 46) := by
  have expected (a : Nat) (ok : treeRankCheck38 a = true) :
      treeRanks38 a = (ranks38[a]?.getD 46) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow38_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow38_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK38 : treeCoeff38 = packCoeff38 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK38 treeRankOK38

theorem treeFastOK38 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast38 B tags = fast38 B tags := by
  unfold treeFast38 fast38
  rw [treeCoeffOK38]

end Erdos23Certificate90H8Core
