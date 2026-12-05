import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets72 : Array ℕ := #[]
private def witnesses72 : ℕ × ℕ := (0, 0x0)
private theorem source72 : table11.word 72 = 0x1128919e0499b3 := by decide +kernel
private theorem verified72 : checkLocalExtensions 11 26 0x1128919e0499b3 targets72 witnesses72 = true := by
  decide +kernel
private theorem indices72 : checkTargetIndices table12 targets72 [] = true := by
  decide +kernel
private theorem accepts72 : LocalRowAccepted (table11.word 72) :=
  acceptLocalRow source72 verified72 indices72

private def targets73 : Array ℕ := #[0x33020c8919e0499b3]
private def witnesses73 : ℕ × ℕ := (1, 0xba987654321000000660)
private theorem source73 : table11.word 73 = 0x20c8919e0499b3 := by decide +kernel
private theorem verified73 : checkLocalExtensions 11 26 0x20c8919e0499b3 targets73 witnesses73 = true := by
  decide +kernel
private theorem indices73 : checkTargetIndices table12 targets73 [61] = true := by
  decide +kernel
private theorem accepts73 : LocalRowAccepted (table11.word 73) :=
  acceptLocalRow source73 verified73 indices73

private def targets74 : Array ℕ := #[0x3901124619e0499b3]
private def witnesses74 : ℕ × ℕ := (1, 0xa6b87954321000000606)
private theorem source74 : table11.word 74 = 0x2c08919e0499b3 := by decide +kernel
private theorem verified74 : checkLocalExtensions 11 26 0x2c08919e0499b3 targets74 witnesses74 = true := by
  decide +kernel
private theorem indices74 : checkTargetIndices table12 targets74 [10] = true := by
  decide +kernel
private theorem accepts74 : LocalRowAccepted (table11.word 74) :=
  acceptLocalRow source74 verified74 indices74

private def targets75 : Array ℕ := #[0x3303048919e0499b3]
private def witnesses75 : ℕ × ℕ := (1, 0xba987654321000000660)
private theorem source75 : table11.word 75 = 0x3048919e0499b3 := by decide +kernel
private theorem verified75 : checkLocalExtensions 11 26 0x3048919e0499b3 targets75 witnesses75 = true := by
  decide +kernel
private theorem indices75 : checkTargetIndices table12 targets75 [62] = true := by
  decide +kernel
private theorem accepts75 : LocalRowAccepted (table11.word 75) :=
  acceptLocalRow source75 verified75 indices75

private def targets76 : Array ℕ := #[]
private def witnesses76 : ℕ × ℕ := (0, 0x0)
private theorem source76 : table11.word 76 = 0x4a08919e0499b3 := by decide +kernel
private theorem verified76 : checkLocalExtensions 11 26 0x4a08919e0499b3 targets76 witnesses76 = true := by
  decide +kernel
private theorem indices76 : checkTargetIndices table12 targets76 [] = true := by
  decide +kernel
private theorem accepts76 : LocalRowAccepted (table11.word 76) :=
  acceptLocalRow source76 verified76 indices76

private def targets77 : Array ℕ := #[0x33020c8919e0499b3, 0x3303048919e0499b3]
private def witnesses77 : ℕ × ℕ := (3, 0xab9876543120000105840000ab9876543210000105820000ab987654321000000506)
private theorem source77 : table11.word 77 = 0x4c08919e0499b3 := by decide +kernel
private theorem verified77 : checkLocalExtensions 11 26 0x4c08919e0499b3 targets77 witnesses77 = true := by
  decide +kernel
private theorem indices77 : checkTargetIndices table12 targets77 [61, 62] = true := by
  decide +kernel
private theorem accepts77 : LocalRowAccepted (table11.word 77) :=
  acceptLocalRow source77 verified77 indices77

private def targets78 : Array ℕ := #[]
private def witnesses78 : ℕ × ℕ := (0, 0x0)
private theorem source78 : table11.word 78 = 0x20d0619e0499b3 := by decide +kernel
private theorem verified78 : checkLocalExtensions 11 26 0x20d0619e0499b3 targets78 witnesses78 = true := by
  decide +kernel
private theorem indices78 : checkTargetIndices table12 targets78 [] = true := by
  decide +kernel
private theorem accepts78 : LocalRowAccepted (table11.word 78) :=
  acceptLocalRow source78 verified78 indices78

private def targets79 : Array ℕ := #[]
private def witnesses79 : ℕ × ℕ := (0, 0x0)
private theorem source79 : table11.word 79 = 0x2850619e0499b3 := by decide +kernel
private theorem verified79 : checkLocalExtensions 11 26 0x2850619e0499b3 targets79 witnesses79 = true := by
  decide +kernel
private theorem indices79 : checkTargetIndices table12 targets79 [] = true := by
  decide +kernel
private theorem accepts79 : LocalRowAccepted (table11.word 79) :=
  acceptLocalRow source79 verified79 indices79

private def targets80 : Array ℕ := #[0x3303050619e0499b3]
private def witnesses80 : ℕ × ℕ := (1, 0xba987654321000000660)
private theorem source80 : table11.word 80 = 0x3050619e0499b3 := by decide +kernel
private theorem verified80 : checkLocalExtensions 11 26 0x3050619e0499b3 targets80 witnesses80 = true := by
  decide +kernel
private theorem indices80 : checkTargetIndices table12 targets80 [63] = true := by
  decide +kernel
private theorem accepts80 : LocalRowAccepted (table11.word 80) :=
  acceptLocalRow source80 verified80 indices80

private def targets81 : Array ℕ := #[]
private def witnesses81 : ℕ × ℕ := (0, 0x0)
private theorem source81 : table11.word 81 = 0x4130619e0499b3 := by decide +kernel
private theorem verified81 : checkLocalExtensions 11 26 0x4130619e0499b3 targets81 witnesses81 = true := by
  decide +kernel
private theorem indices81 : checkTargetIndices table12 targets81 [] = true := by
  decide +kernel
private theorem accepts81 : LocalRowAccepted (table11.word 81) :=
  acceptLocalRow source81 verified81 indices81

private def targets82 : Array ℕ := #[]
private def witnesses82 : ℕ × ℕ := (0, 0x0)
private theorem source82 : table11.word 82 = 0x4230619e0499b3 := by decide +kernel
private theorem verified82 : checkLocalExtensions 11 26 0x4230619e0499b3 targets82 witnesses82 = true := by
  decide +kernel
private theorem indices82 : checkTargetIndices table12 targets82 [] = true := by
  decide +kernel
private theorem accepts82 : LocalRowAccepted (table11.word 82) :=
  acceptLocalRow source82 verified82 indices82

private def targets83 : Array ℕ := #[]
private def witnesses83 : ℕ × ℕ := (0, 0x0)
private theorem source83 : table11.word 83 = 0x4430619e0499b3 := by decide +kernel
private theorem verified83 : checkLocalExtensions 11 26 0x4430619e0499b3 targets83 witnesses83 = true := by
  decide +kernel
private theorem indices83 : checkTargetIndices table12 targets83 [] = true := by
  decide +kernel
private theorem accepts83 : LocalRowAccepted (table11.word 83) :=
  acceptLocalRow source83 verified83 indices83

theorem localBlock6 (i : ℕ) (hi : 72 ≤ i ∧ i < 84) :
    LocalRowAccepted (table11.word i) := by
  by_cases h72 : i = 72
  · rw [h72]; exact accepts72
  by_cases h73 : i = 73
  · rw [h73]; exact accepts73
  by_cases h74 : i = 74
  · rw [h74]; exact accepts74
  by_cases h75 : i = 75
  · rw [h75]; exact accepts75
  by_cases h76 : i = 76
  · rw [h76]; exact accepts76
  by_cases h77 : i = 77
  · rw [h77]; exact accepts77
  by_cases h78 : i = 78
  · rw [h78]; exact accepts78
  by_cases h79 : i = 79
  · rw [h79]; exact accepts79
  by_cases h80 : i = 80
  · rw [h80]; exact accepts80
  by_cases h81 : i = 81
  · rw [h81]; exact accepts81
  by_cases h82 : i = 82
  · rw [h82]; exact accepts82
  rw [show i = 83 by omega]; exact accepts83
end Erdos23Residual25D12
