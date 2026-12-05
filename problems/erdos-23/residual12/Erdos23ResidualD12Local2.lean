import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets12 : Array ℕ := #[0x3412c01919e0499b3]
private def witnesses12 : ℕ × ℕ := (1, 0xab897654321000000660)
private theorem source12 : table11.word 12 = 0x3041919e0499b3 := by decide +kernel
private theorem verified12 : checkLocalExtensions 11 26 0x3041919e0499b3 targets12 witnesses12 = true := by
  decide +kernel
private theorem indices12 : checkTargetIndices table12 targets12 [6] = true := by
  decide +kernel
private theorem accepts12 : LocalRowAccepted (table11.word 12) :=
  acceptLocalRow source12 verified12 indices12

private def targets13 : Array ℕ := #[]
private def witnesses13 : ℕ × ℕ := (0, 0x0)
private theorem source13 : table11.word 13 = 0x6041919e0499b3 := by decide +kernel
private theorem verified13 : checkLocalExtensions 11 26 0x6041919e0499b3 targets13 witnesses13 = true := by
  decide +kernel
private theorem indices13 : checkTargetIndices table12 targets13 [] = true := by
  decide +kernel
private theorem accepts13 : LocalRowAccepted (table11.word 13) :=
  acceptLocalRow source13 verified13 indices13

private def targets14 : Array ℕ := #[]
private def witnesses14 : ℕ × ℕ := (0, 0x0)
private theorem source14 : table11.word 14 = 0x6401919e0499b3 := by decide +kernel
private theorem verified14 : checkLocalExtensions 11 26 0x6401919e0499b3 targets14 witnesses14 = true := by
  decide +kernel
private theorem indices14 : checkTargetIndices table12 targets14 [] = true := by
  decide +kernel
private theorem accepts14 : LocalRowAccepted (table11.word 14) :=
  acceptLocalRow source14 verified14 indices14

private def targets15 : Array ℕ := #[]
private def witnesses15 : ℕ × ℕ := (0, 0x0)
private theorem source15 : table11.word 15 = 0x6801919e0499b3 := by decide +kernel
private theorem verified15 : checkLocalExtensions 11 26 0x6801919e0499b3 targets15 witnesses15 = true := by
  decide +kernel
private theorem indices15 : checkTargetIndices table12 targets15 [] = true := by
  decide +kernel
private theorem accepts15 : LocalRowAccepted (table11.word 15) :=
  acceptLocalRow source15 verified15 indices15

private def targets16 : Array ℕ := #[0x3c00e01919e0499b3]
private def witnesses16 : ℕ × ℕ := (1, 0xab987654321000000470)
private theorem source16 : table11.word 16 = 0x7001919e0499b3 := by decide +kernel
private theorem verified16 : checkLocalExtensions 11 26 0x7001919e0499b3 targets16 witnesses16 = true := by
  decide +kernel
private theorem indices16 : checkTargetIndices table12 targets16 [5] = true := by
  decide +kernel
private theorem accepts16 : LocalRowAccepted (table11.word 16) :=
  acceptLocalRow source16 verified16 indices16

private def targets17 : Array ℕ := #[]
private def witnesses17 : ℕ × ℕ := (0, 0x0)
private theorem source17 : table11.word 17 = 0x622919e0499b3 := by decide +kernel
private theorem verified17 : checkLocalExtensions 11 26 0x622919e0499b3 targets17 witnesses17 = true := by
  decide +kernel
private theorem indices17 : checkTargetIndices table12 targets17 [] = true := by
  decide +kernel
private theorem accepts17 : LocalRowAccepted (table11.word 17) :=
  acceptLocalRow source17 verified17 indices17

private def targets18 : Array ℕ := #[0x3c008c2919e0499b3]
private def witnesses18 : ℕ × ℕ := (1, 0xba987654321000000780)
private theorem source18 : table11.word 18 = 0x8c2919e0499b3 := by decide +kernel
private theorem verified18 : checkLocalExtensions 11 26 0x8c2919e0499b3 targets18 witnesses18 = true := by
  decide +kernel
private theorem indices18 : checkTargetIndices table12 targets18 [7] = true := by
  decide +kernel
private theorem accepts18 : LocalRowAccepted (table11.word 18) :=
  acceptLocalRow source18 verified18 indices18

private def targets19 : Array ℕ := #[0x94f026816d0a4873]
private def witnesses19 : ℕ × ℕ := (1, 0x26a37b59481000000780)
private theorem source19 : table11.word 19 = 0xe02919e0499b3 := by decide +kernel
private theorem verified19 : checkLocalExtensions 11 26 0xe02919e0499b3 targets19 witnesses19 = true := by
  decide +kernel
private theorem indices19 : checkTargetIndices table12 targets19 [2] = true := by
  decide +kernel
private theorem accepts19 : LocalRowAccepted (table11.word 19) :=
  acceptLocalRow source19 verified19 indices19

private def targets20 : Array ℕ := #[0x3a010c2919e0499b3]
private def witnesses20 : ℕ × ℕ := (1, 0xba987654321000000740)
private theorem source20 : table11.word 20 = 0x10c2919e0499b3 := by decide +kernel
private theorem verified20 : checkLocalExtensions 11 26 0x10c2919e0499b3 targets20 witnesses20 = true := by
  decide +kernel
private theorem indices20 : checkTargetIndices table12 targets20 [9] = true := by
  decide +kernel
private theorem accepts20 : LocalRowAccepted (table11.word 20) :=
  acceptLocalRow source20 verified20 indices20

private def targets21 : Array ℕ := #[0x3a01122919e0499b3]
private def witnesses21 : ℕ × ℕ := (1, 0xba987654321000000740)
private theorem source21 : table11.word 21 = 0x1122919e0499b3 := by decide +kernel
private theorem verified21 : checkLocalExtensions 11 26 0x1122919e0499b3 targets21 witnesses21 = true := by
  decide +kernel
private theorem indices21 : checkTargetIndices table12 targets21 [11] = true := by
  decide +kernel
private theorem accepts21 : LocalRowAccepted (table11.word 21) :=
  acceptLocalRow source21 verified21 indices21

private def targets22 : Array ℕ := #[]
private def witnesses22 : ℕ × ℕ := (0, 0x0)
private theorem source22 : table11.word 22 = 0x20c2919e0499b3 := by decide +kernel
private theorem verified22 : checkLocalExtensions 11 26 0x20c2919e0499b3 targets22 witnesses22 = true := by
  decide +kernel
private theorem indices22 : checkTargetIndices table12 targets22 [] = true := by
  decide +kernel
private theorem accepts22 : LocalRowAccepted (table11.word 22) :=
  acceptLocalRow source22 verified22 indices22

private def targets23 : Array ℕ := #[0x3422842919e0499b3]
private def witnesses23 : ℕ × ℕ := (1, 0xba987654321000000684)
private theorem source23 : table11.word 23 = 0x2842919e0499b3 := by decide +kernel
private theorem verified23 : checkLocalExtensions 11 26 0x2842919e0499b3 targets23 witnesses23 = true := by
  decide +kernel
private theorem indices23 : checkTargetIndices table12 targets23 [12] = true := by
  decide +kernel
private theorem accepts23 : LocalRowAccepted (table11.word 23) :=
  acceptLocalRow source23 verified23 indices23

theorem localBlock1 (i : ℕ) (hi : 12 ≤ i ∧ i < 24) :
    LocalRowAccepted (table11.word i) := by
  by_cases h12 : i = 12
  · rw [h12]; exact accepts12
  by_cases h13 : i = 13
  · rw [h13]; exact accepts13
  by_cases h14 : i = 14
  · rw [h14]; exact accepts14
  by_cases h15 : i = 15
  · rw [h15]; exact accepts15
  by_cases h16 : i = 16
  · rw [h16]; exact accepts16
  by_cases h17 : i = 17
  · rw [h17]; exact accepts17
  by_cases h18 : i = 18
  · rw [h18]; exact accepts18
  by_cases h19 : i = 19
  · rw [h19]; exact accepts19
  by_cases h20 : i = 20
  · rw [h20]; exact accepts20
  by_cases h21 : i = 21
  · rw [h21]; exact accepts21
  by_cases h22 : i = 22
  · rw [h22]; exact accepts22
  rw [show i = 23 by omega]; exact accepts23
end Erdos23Residual25D12
