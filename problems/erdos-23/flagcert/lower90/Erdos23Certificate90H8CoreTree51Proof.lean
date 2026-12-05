import Erdos23Certificate90H8CoreTree51RankW000
import Erdos23Certificate90H8CoreTree51RankW064
import Erdos23Certificate90H8CoreTree51RankW128
import Erdos23Certificate90H8CoreTree51RankW192
import Erdos23Certificate90H8CoreTree51RankW256
import Erdos23Certificate90H8CoreTree51RankW320
import Erdos23Certificate90H8CoreTree51RankW384
import Erdos23Certificate90H8CoreTree51RankW448
import Erdos23Certificate90H8CoreTree51RowW000
import Erdos23Certificate90H8CoreTree51RowW008
import Erdos23Certificate90H8CoreTree51RowW016
import Erdos23Certificate90H8CoreTree51RowW024
import Erdos23Certificate90H8CoreTree51RowW032
import Erdos23Certificate90H8CoreTree51RowW040
import Erdos23Certificate90H8CoreTree51RowW048
import Erdos23Certificate90H8CoreTree51RowW056
import Erdos23Certificate90H8CoreTree51RowW064
import Erdos23Certificate90H8CoreTree51RowW072
import Erdos23Certificate90H8CoreTree51RowW080
import Erdos23Certificate90H8CoreTree51RowW088
import Erdos23Certificate90H8CoreTree51RowW096
import Erdos23Certificate90H8CoreTree51RowW104
import Erdos23Certificate90H8CoreTree51RowW112
import Erdos23Certificate90H8CoreTree51RowW120
import Erdos23Certificate90H8CoreTree51RowW128
import Erdos23Certificate90H8CoreTree51RowW136
import Erdos23Certificate90H8CoreTree51RowW144
import Erdos23Certificate90H8CoreTree51RowW152
import Erdos23Certificate90H8CoreTree51RowW160
import Erdos23Certificate90H8CoreTree51RowW168
import Erdos23Certificate90H8CoreTree51RowW176
import Erdos23Certificate90H8CoreTree51Data
import FlagReplayIndexedCoefficientProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

private theorem treeRowOK51 (i : Nat) (hi : i < 177) : treeRows51 i = (packed51[i]?.getD 0) := by
  have expected (a : Nat) (ok : treeRowCheck51 a = true) :
      treeRows51 a = (packed51[a]?.getD 0) := of_decide_eq_true ok
  by_cases h8 : i < 8
  · let j := i - 0
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h16 : i < 16
  · let j := i - 8
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+8 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_8) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h24 : i < 24
  · let j := i - 16
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+16 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_16) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h32 : i < 32
  · let j := i - 24
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+24 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_24) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h40 : i < 40
  · let j := i - 32
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+32 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_32) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h48 : i < 48
  · let j := i - 40
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+40 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_40) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h56 : i < 56
  · let j := i - 48
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+48 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_48) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h64 : i < 64
  · let j := i - 56
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+56 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_56) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h72 : i < 72
  · let j := i - 64
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h80 : i < 80
  · let j := i - 72
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+72 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_72) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h88 : i < 88
  · let j := i - 80
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+80 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_80) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h96 : i < 96
  · let j := i - 88
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+88 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_88) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h104 : i < 104
  · let j := i - 96
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+96 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_96) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h112 : i < 112
  · let j := i - 104
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+104 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_104) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h120 : i < 120
  · let j := i - 112
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+112 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_112) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 120
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+120 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_120) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h136 : i < 136
  · let j := i - 128
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h144 : i < 144
  · let j := i - 136
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+136 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_136) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h152 : i < 152
  · let j := i - 144
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+144 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_144) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h160 : i < 160
  · let j := i - 152
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+152 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_152) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h168 : i < 168
  · let j := i - 160
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+160 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_160) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h176 : i < 176
  · let j := i - 168
    have hJ : j < 8 := by dsimp [j] <;> omega
    have eq : j+168 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRowWindow51_168) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 176
  have hJ : j < 1 := by dsimp [j] <;> omega
  have eq : j+176 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRowWindow51_176) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

private theorem treeRankOK51 (i : Nat) (hi : i < 512) : treeRanks51 i = (ranks51[i]?.getD 177) := by
  have expected (a : Nat) (ok : treeRankCheck51 a = true) :
      treeRanks51 a = (ranks51[a]?.getD 177) := of_decide_eq_true ok
  by_cases h64 : i < 64
  · let j := i - 0
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+0 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_0) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h128 : i < 128
  · let j := i - 64
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+64 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_64) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h192 : i < 192
  · let j := i - 128
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+128 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_128) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h256 : i < 256
  · let j := i - 192
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+192 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_192) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h320 : i < 320
  · let j := i - 256
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+256 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_256) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h384 : i < 384
  · let j := i - 320
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+320 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_320) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  by_cases h448 : i < 448
  · let j := i - 384
    have hJ : j < 64 := by dsimp [j] <;> omega
    have eq : j+384 = i := by dsimp [j] <;> omega
    have value := List.all_eq_true.mp (treeRankWindow51_384) j (List.mem_range.mpr hJ)
    exact expected i (eq ▸ value)
  let j := i - 448
  have hJ : j < 64 := by dsimp [j] <;> omega
  have eq : j+448 = i := by dsimp [j] <;> omega
  have value := List.all_eq_true.mp (treeRankWindow51_448) j (List.mem_range.mpr hJ)
  exact expected i (eq ▸ value)

theorem treeCoeffOK51 : treeCoeff51 = packCoeff51 :=
  indexedPackedCoefficient_eq (by decide) _ _ _ _ _ _ _ treeRowOK51 treeRankOK51

theorem treeFastOK51 (B : Matrix 8) (tags : List (RootTag 8)) :
    treeFast51 B tags = fast51 B tags := by
  unfold treeFast51 fast51
  rw [treeCoeffOK51]

end Erdos23Certificate90H8Core
