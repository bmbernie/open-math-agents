import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets36 : Array ℕ := #[0x3422842919e0499b3, 0x3c00e03119e0499b3]
private def witnesses36 : ℕ × ℕ := (2, 0xab89673052140001048900006735ab89204100000486)
private theorem source36 : table11.word 36 = 0x6803119e0499b3 := by decide +kernel
private theorem verified36 : checkLocalExtensions 11 26 0x6803119e0499b3 targets36 witnesses36 = true := by
  decide +kernel
private theorem indices36 : checkTargetIndices table12 targets36 [12, 14] = true := by
  decide +kernel
private theorem accepts36 : LocalRowAccepted (table11.word 36) :=
  acceptLocalRow source36 verified36 indices36

private def targets37 : Array ℕ := #[]
private def witnesses37 : ℕ × ℕ := (0, 0x0)
private theorem source37 : table11.word 37 = 0x8c4619e0499b3 := by decide +kernel
private theorem verified37 : checkLocalExtensions 11 26 0x8c4619e0499b3 targets37 witnesses37 = true := by
  decide +kernel
private theorem indices37 : checkTargetIndices table12 targets37 [] = true := by
  decide +kernel
private theorem accepts37 : LocalRowAccepted (table11.word 37) :=
  acceptLocalRow source37 verified37 indices37

private def targets38 : Array ℕ := #[0x3c00e04619e0499b3]
private def witnesses38 : ℕ × ℕ := (1, 0xba987654321000000780)
private theorem source38 : table11.word 38 = 0xe04619e0499b3 := by decide +kernel
private theorem verified38 : checkLocalExtensions 11 26 0xe04619e0499b3 targets38 witnesses38 = true := by
  decide +kernel
private theorem indices38 : checkTargetIndices table12 targets38 [19] = true := by
  decide +kernel
private theorem accepts38 : LocalRowAccepted (table11.word 38) :=
  acceptLocalRow source38 verified38 indices38

private def targets39 : Array ℕ := #[0x39010c4619e0499b3]
private def witnesses39 : ℕ × ℕ := (1, 0xba987654321000000720)
private theorem source39 : table11.word 39 = 0x10c4619e0499b3 := by decide +kernel
private theorem verified39 : checkLocalExtensions 11 26 0x10c4619e0499b3 targets39 witnesses39 = true := by
  decide +kernel
private theorem indices39 : checkTargetIndices table12 targets39 [20] = true := by
  decide +kernel
private theorem accepts39 : LocalRowAccepted (table11.word 39) :=
  acceptLocalRow source39 verified39 indices39

private def targets40 : Array ℕ := #[0x3901124619e0499b3]
private def witnesses40 : ℕ × ℕ := (1, 0xba987654321000000720)
private theorem source40 : table11.word 40 = 0x1124619e0499b3 := by decide +kernel
private theorem verified40 : checkLocalExtensions 11 26 0x1124619e0499b3 targets40 witnesses40 = true := by
  decide +kernel
private theorem indices40 : checkTargetIndices table12 targets40 [10] = true := by
  decide +kernel
private theorem accepts40 : LocalRowAccepted (table11.word 40) :=
  acceptLocalRow source40 verified40 indices40

private def targets41 : Array ℕ := #[]
private def witnesses41 : ℕ × ℕ := (0, 0x0)
private theorem source41 : table11.word 41 = 0x20c4619e0499b3 := by decide +kernel
private theorem verified41 : checkLocalExtensions 11 26 0x20c4619e0499b3 targets41 witnesses41 = true := by
  decide +kernel
private theorem indices41 : checkTargetIndices table12 targets41 [] = true := by
  decide +kernel
private theorem accepts41 : LocalRowAccepted (table11.word 41) :=
  acceptLocalRow source41 verified41 indices41

private def targets42 : Array ℕ := #[]
private def witnesses42 : ℕ × ℕ := (0, 0x0)
private theorem source42 : table11.word 42 = 0x2844619e0499b3 := by decide +kernel
private theorem verified42 : checkLocalExtensions 11 26 0x2844619e0499b3 targets42 witnesses42 = true := by
  decide +kernel
private theorem indices42 : checkTargetIndices table12 targets42 [] = true := by
  decide +kernel
private theorem accepts42 : LocalRowAccepted (table11.word 42) :=
  acceptLocalRow source42 verified42 indices42

private def targets43 : Array ℕ := #[0x310b044619e0499b3, 0x3183044619e0499b3]
private def witnesses43 : ℕ × ℕ := (3, 0xba9876543210000106300000ba9876540213000006280000ba987654321000000621)
private theorem source43 : table11.word 43 = 0x3044619e0499b3 := by decide +kernel
private theorem verified43 : checkLocalExtensions 11 26 0x3044619e0499b3 targets43 witnesses43 = true := by
  decide +kernel
private theorem indices43 : checkTargetIndices table12 targets43 [22, 24] = true := by
  decide +kernel
private theorem accepts43 : LocalRowAccepted (table11.word 43) :=
  acceptLocalRow source43 verified43 indices43

private def targets44 : Array ℕ := #[]
private def witnesses44 : ℕ × ℕ := (0, 0x0)
private theorem source44 : table11.word 44 = 0x4124619e0499b3 := by decide +kernel
private theorem verified44 : checkLocalExtensions 11 26 0x4124619e0499b3 targets44 witnesses44 = true := by
  decide +kernel
private theorem indices44 : checkTargetIndices table12 targets44 [] = true := by
  decide +kernel
private theorem accepts44 : LocalRowAccepted (table11.word 44) :=
  acceptLocalRow source44 verified44 indices44

private def targets45 : Array ℕ := #[]
private def witnesses45 : ℕ × ℕ := (0, 0x0)
private theorem source45 : table11.word 45 = 0x4224619e0499b3 := by decide +kernel
private theorem verified45 : checkLocalExtensions 11 26 0x4224619e0499b3 targets45 witnesses45 = true := by
  decide +kernel
private theorem indices45 : checkTargetIndices table12 targets45 [] = true := by
  decide +kernel
private theorem accepts45 : LocalRowAccepted (table11.word 45) :=
  acceptLocalRow source45 verified45 indices45

private def targets46 : Array ℕ := #[0x310b044619e0499b3]
private def witnesses46 : ℕ × ℕ := (2, 0xab9876543120000005840000ab987654321000000582)
private theorem source46 : table11.word 46 = 0x4424619e0499b3 := by decide +kernel
private theorem verified46 : checkLocalExtensions 11 26 0x4424619e0499b3 targets46 witnesses46 = true := by
  decide +kernel
private theorem indices46 : checkTargetIndices table12 targets46 [22] = true := by
  decide +kernel
private theorem accepts46 : LocalRowAccepted (table11.word 46) :=
  acceptLocalRow source46 verified46 indices46

private def targets47 : Array ℕ := #[0x3183044619e0499b3]
private def witnesses47 : ℕ × ℕ := (2, 0xab9876543120000005840000ab987654321000000582)
private theorem source47 : table11.word 47 = 0x4604619e0499b3 := by decide +kernel
private theorem verified47 : checkLocalExtensions 11 26 0x4604619e0499b3 targets47 witnesses47 = true := by
  decide +kernel
private theorem indices47 : checkTargetIndices table12 targets47 [24] = true := by
  decide +kernel
private theorem accepts47 : LocalRowAccepted (table11.word 47) :=
  acceptLocalRow source47 verified47 indices47

theorem localBlock3 (i : ℕ) (hi : 36 ≤ i ∧ i < 48) :
    LocalRowAccepted (table11.word i) := by
  by_cases h36 : i = 36
  · rw [h36]; exact accepts36
  by_cases h37 : i = 37
  · rw [h37]; exact accepts37
  by_cases h38 : i = 38
  · rw [h38]; exact accepts38
  by_cases h39 : i = 39
  · rw [h39]; exact accepts39
  by_cases h40 : i = 40
  · rw [h40]; exact accepts40
  by_cases h41 : i = 41
  · rw [h41]; exact accepts41
  by_cases h42 : i = 42
  · rw [h42]; exact accepts42
  by_cases h43 : i = 43
  · rw [h43]; exact accepts43
  by_cases h44 : i = 44
  · rw [h44]; exact accepts44
  by_cases h45 : i = 45
  · rw [h45]; exact accepts45
  by_cases h46 : i = 46
  · rw [h46]; exact accepts46
  rw [show i = 47 by omega]; exact accepts47
end Erdos23Residual25D12
