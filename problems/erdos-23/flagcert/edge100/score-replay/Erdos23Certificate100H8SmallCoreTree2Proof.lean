import Erdos23Certificate100H8SmallCoreTree2RankW000
import Erdos23Certificate100H8SmallCoreTree2RankW064
import Erdos23Certificate100H8SmallCoreTree2RowW000
import Erdos23Certificate100H8SmallCoreTree2RowW008
import Erdos23Certificate100H8SmallCoreTree2RowW016
import Erdos23Certificate100H8SmallCoreTree2RowW024
import Erdos23Certificate100H8SmallCoreTree2Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK2 (i : Nat) (hi : i < 32) : treeRows2 i = (packed2[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck2 a = true) :
      treeRows2 a = (packed2[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow2_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow2_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow2_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 24
  have hJ : j < 8 := by dsimp [j] <;> omega
  have eq : j+24 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow2_24) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK2 (i : Nat) (hi : i < 128) : treeRanks2 i = (ranks2[i]?.getD 32) := by
  have expected (a : Nat) (ok : treeRankCheck2 a = true) :
      treeRanks2 a = (ranks2[a]?.getD 32) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow2_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 64
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+64 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow2_64) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK2 : treeCoeff2 = packCoeff2 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK2 treeRankOK2

theorem treeFastOK2 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast2 B tags = fast2 B tags := by
  unfold treeFast2 fast2
  rw [treeCoeffOK2]

end Erdos23Certificate100H8SmallCore
