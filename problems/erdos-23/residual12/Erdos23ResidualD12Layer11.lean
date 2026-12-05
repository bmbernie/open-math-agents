import Erdos23ResidualD12Layer11Replay1
import Erdos23ResidualD12Layer11Replay2
import Erdos23ResidualD12Layer11Replay3
import Erdos23ResidualD12Layer11Replay4
import Erdos23ResidualD12Layer11Replay5
import Erdos23ResidualD12Layer11Replay6

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

private theorem checked11_use {begin count : ℕ}
    (h : checksWordTableWindow 10 22 masks10 table11 bridge11 begin count = true)
    (i : Fin masks10.size) (hi : begin ≤ i.val ∧ i.val < begin + count) :
    checksRow 10 22 masks10[i.val] masks11 (unpackWitnesses (bridge11[i.val]?.getD (0, 0))) :=
  checked_word_table_window h i hi

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem checked11 : ∀ i : Fin masks10.size, checksRow 10 22 masks10[i.val] masks11 (unpackWitnesses (bridge11[i.val]?.getD (0, 0))) := by
  intro i
  have hi : i.val < 424 := i.isLt
  by_cases h208 : i.val < 208
  · by_cases h96 : i.val < 96
    · by_cases h48 : i.val < 48
      · by_cases h16 : i.val < 16
        · exact checked11_use checked11_0 i ⟨by omega, by omega⟩
        · by_cases h32 : i.val < 32
          · exact checked11_use checked11_1 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_2 i ⟨by omega, by omega⟩
      · by_cases h64 : i.val < 64
        · exact checked11_use checked11_3 i ⟨by omega, by omega⟩
        · by_cases h80 : i.val < 80
          · exact checked11_use checked11_4 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_5 i ⟨by omega, by omega⟩
    · by_cases h144 : i.val < 144
      · by_cases h112 : i.val < 112
        · exact checked11_use checked11_6 i ⟨by omega, by omega⟩
        · by_cases h128 : i.val < 128
          · exact checked11_use checked11_7 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_8 i ⟨by omega, by omega⟩
      · by_cases h176 : i.val < 176
        · by_cases h160 : i.val < 160
          · exact checked11_use checked11_9 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_10 i ⟨by omega, by omega⟩
        · by_cases h192 : i.val < 192
          · exact checked11_use checked11_11 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_12 i ⟨by omega, by omega⟩
  · by_cases h320 : i.val < 320
    · by_cases h256 : i.val < 256
      · by_cases h224 : i.val < 224
        · exact checked11_use checked11_13 i ⟨by omega, by omega⟩
        · by_cases h240 : i.val < 240
          · exact checked11_use checked11_14 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_15 i ⟨by omega, by omega⟩
      · by_cases h288 : i.val < 288
        · by_cases h272 : i.val < 272
          · exact checked11_use checked11_16 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_17 i ⟨by omega, by omega⟩
        · by_cases h304 : i.val < 304
          · exact checked11_use checked11_18 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_19 i ⟨by omega, by omega⟩
    · by_cases h368 : i.val < 368
      · by_cases h336 : i.val < 336
        · exact checked11_use checked11_20 i ⟨by omega, by omega⟩
        · by_cases h352 : i.val < 352
          · exact checked11_use checked11_21 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_22 i ⟨by omega, by omega⟩
      · by_cases h400 : i.val < 400
        · by_cases h384 : i.val < 384
          · exact checked11_use checked11_23 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_24 i ⟨by omega, by omega⟩
        · by_cases h416 : i.val < 416
          · exact checked11_use checked11_25 i ⟨by omega, by omega⟩
          · exact checked11_use checked11_26 i ⟨by omega, by omega⟩
theorem covered11 : Covers 11 22 masks11.toList :=
  checked_layer_packed (n := 10) (lower := 22) (by decide) covered10 checked11


end Erdos23Residual25D12
