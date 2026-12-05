import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets1092 : Array ℕ := #[]
private def witnesses1092 : ℕ × ℕ := (0, 0x0)
private theorem source1092 : table11.word 1092 = 0x38019ccce5b3 := by decide +kernel
private theorem verified1092 : checkLocalExtensions 11 26 0x38019ccce5b3 targets1092 witnesses1092 = true := by
  decide +kernel
private theorem indices1092 : checkTargetIndices table12 targets1092 [] = true := by
  decide +kernel
private theorem accepts1092 : LocalRowAccepted (table11.word 1092) :=
  acceptLocalRow source1092 verified1092 indices1092

private def targets1093 : Array ℕ := #[]
private def witnesses1093 : ℕ × ℕ := (0, 0x0)
private theorem source1093 : table11.word 1093 = 0x58019ccce5b3 := by decide +kernel
private theorem verified1093 : checkLocalExtensions 11 26 0x58019ccce5b3 targets1093 witnesses1093 = true := by
  decide +kernel
private theorem indices1093 : checkTargetIndices table12 targets1093 [] = true := by
  decide +kernel
private theorem accepts1093 : LocalRowAccepted (table11.word 1093) :=
  acceptLocalRow source1093 verified1093 indices1093

private def targets1094 : Array ℕ := #[]
private def witnesses1094 : ℕ × ℕ := (0, 0x0)
private theorem source1094 : table11.word 1094 = 0x1018019ccce5b3 := by decide +kernel
private theorem verified1094 : checkLocalExtensions 11 26 0x1018019ccce5b3 targets1094 witnesses1094 = true := by
  decide +kernel
private theorem indices1094 : checkTargetIndices table12 targets1094 [] = true := by
  decide +kernel
private theorem accepts1094 : LocalRowAccepted (table11.word 1094) :=
  acceptLocalRow source1094 verified1094 indices1094

private def targets1095 : Array ℕ := #[]
private def witnesses1095 : ℕ × ℕ := (0, 0x0)
private theorem source1095 : table11.word 1095 = 0x2018019ccce5b3 := by decide +kernel
private theorem verified1095 : checkLocalExtensions 11 26 0x2018019ccce5b3 targets1095 witnesses1095 = true := by
  decide +kernel
private theorem indices1095 : checkTargetIndices table12 targets1095 [] = true := by
  decide +kernel
private theorem accepts1095 : LocalRowAccepted (table11.word 1095) :=
  acceptLocalRow source1095 verified1095 indices1095

private def targets1096 : Array ℕ := #[0x300b018019ccce5b3, 0x3013018019ccce5b3]
private def witnesses1096 : ℕ × ℕ := (7, 0xba9875243160000106400000ba9876243150000106200000ba9876530214000006100000ba9876540213000006080000ba9876543120000106040000ba9876543210000106020000ba987654321000000601)
private theorem source1096 : table11.word 1096 = 0x3018019ccce5b3 := by decide +kernel
private theorem verified1096 : checkLocalExtensions 11 26 0x3018019ccce5b3 targets1096 witnesses1096 = true := by
  decide +kernel
private theorem indices1096 : checkTargetIndices table12 targets1096 [4690, 4691] = true := by
  decide +kernel
private theorem accepts1096 : LocalRowAccepted (table11.word 1096) :=
  acceptLocalRow source1096 verified1096 indices1096

private def targets1097 : Array ℕ := #[]
private def witnesses1097 : ℕ × ℕ := (0, 0x0)
private theorem source1097 : table11.word 1097 = 0x4018019ccce5b3 := by decide +kernel
private theorem verified1097 : checkLocalExtensions 11 26 0x4018019ccce5b3 targets1097 witnesses1097 = true := by
  decide +kernel
private theorem indices1097 : checkTargetIndices table12 targets1097 [] = true := by
  decide +kernel
private theorem accepts1097 : LocalRowAccepted (table11.word 1097) :=
  acceptLocalRow source1097 verified1097 indices1097

private def targets1098 : Array ℕ := #[0x300b000619ccce5b3, 0x3083000919ccce5b3, 0x3043008119ccce5b3, 0x300b010219ccce5b3, 0x300b018019ccce5b3]
private def witnesses1098 : ℕ × ℕ := (14, 0xab9876543210000405800000a9b875243160000305400000a9b876243150000305200000a9b876543120000305040000a9b876543210000305020000a9b876530214000204900000a9b876540213000204880000a9b872143650000004600000a9b875143620000004440000a9b875243610000004420000a9b876143520000004240000a9b876243510000004220000a9b876504213000104180000a9b87654321000000406)
private theorem source1098 : table11.word 1098 = 0x4038019ccce5b3 := by decide +kernel
private theorem verified1098 : checkLocalExtensions 11 26 0x4038019ccce5b3 targets1098 witnesses1098 = true := by
  decide +kernel
private theorem indices1098 : checkTargetIndices table12 targets1098 [3341, 3413, 3921, 4109, 4690] = true := by
  decide +kernel
private theorem accepts1098 : LocalRowAccepted (table11.word 1098) :=
  acceptLocalRow source1098 verified1098 indices1098

private def targets1099 : Array ℕ := #[0x3103000619ccce5b3, 0x3013000919ccce5b3, 0x3013008119ccce5b3, 0x3023010219ccce5b3, 0x3013018019ccce5b3]
private def witnesses1099 : ℕ × ℕ := (13, 0xab9876543210000405800000a9b875243160000305400000a9b876243150000305200000a9b876543120000305040000a9b876530214000204900000a9b876540213000204880000a9b876543210000204810000a9b872143650000004600000a9b875143620000004440000a9b876143520000004240000a9b876504213000104180000a9b876534210000104110000a9b87654321000010409)
private theorem source1099 : table11.word 1099 = 0x4058019ccce5b3 := by decide +kernel
private theorem verified1099 : checkLocalExtensions 11 26 0x4058019ccce5b3 targets1099 witnesses1099 = true := by
  decide +kernel
private theorem indices1099 : checkTargetIndices table12 targets1099 [3342, 3412, 3920, 4110, 4691] = true := by
  decide +kernel
private theorem accepts1099 : LocalRowAccepted (table11.word 1099) :=
  acceptLocalRow source1099 verified1099 indices1099

private def targets1100 : Array ℕ := #[]
private def witnesses1100 : ℕ × ℕ := (0, 0x0)
private theorem source1100 : table11.word 1100 = 0x20166ccce5b3 := by decide +kernel
private theorem verified1100 : checkLocalExtensions 11 26 0x20166ccce5b3 targets1100 witnesses1100 = true := by
  decide +kernel
private theorem indices1100 : checkTargetIndices table12 targets1100 [] = true := by
  decide +kernel
private theorem accepts1100 : LocalRowAccepted (table11.word 1100) :=
  acceptLocalRow source1100 verified1100 indices1100

private def targets1101 : Array ℕ := #[]
private def witnesses1101 : ℕ × ℕ := (0, 0x0)
private theorem source1101 : table11.word 1101 = 0x40166ccce5b3 := by decide +kernel
private theorem verified1101 : checkLocalExtensions 11 26 0x40166ccce5b3 targets1101 witnesses1101 = true := by
  decide +kernel
private theorem indices1101 : checkTargetIndices table12 targets1101 [] = true := by
  decide +kernel
private theorem accepts1101 : LocalRowAccepted (table11.word 1101) :=
  acceptLocalRow source1101 verified1101 indices1101

private def targets1102 : Array ℕ := #[]
private def witnesses1102 : ℕ × ℕ := (0, 0x0)
private theorem source1102 : table11.word 1102 = 0x100166ccce5b3 := by decide +kernel
private theorem verified1102 : checkLocalExtensions 11 26 0x100166ccce5b3 targets1102 witnesses1102 = true := by
  decide +kernel
private theorem indices1102 : checkTargetIndices table12 targets1102 [] = true := by
  decide +kernel
private theorem accepts1102 : LocalRowAccepted (table11.word 1102) :=
  acceptLocalRow source1102 verified1102 indices1102

private def targets1103 : Array ℕ := #[]
private def witnesses1103 : ℕ × ℕ := (0, 0x0)
private theorem source1103 : table11.word 1103 = 0x4000166ccce5b3 := by decide +kernel
private theorem verified1103 : checkLocalExtensions 11 26 0x4000166ccce5b3 targets1103 witnesses1103 = true := by
  decide +kernel
private theorem indices1103 : checkTargetIndices table12 targets1103 [] = true := by
  decide +kernel
private theorem accepts1103 : LocalRowAccepted (table11.word 1103) :=
  acceptLocalRow source1103 verified1103 indices1103

theorem localBlock91 (i : ℕ) (hi : 1092 ≤ i ∧ i < 1104) :
    LocalRowAccepted (table11.word i) := by
  by_cases h1092 : i = 1092
  · rw [h1092]; exact accepts1092
  by_cases h1093 : i = 1093
  · rw [h1093]; exact accepts1093
  by_cases h1094 : i = 1094
  · rw [h1094]; exact accepts1094
  by_cases h1095 : i = 1095
  · rw [h1095]; exact accepts1095
  by_cases h1096 : i = 1096
  · rw [h1096]; exact accepts1096
  by_cases h1097 : i = 1097
  · rw [h1097]; exact accepts1097
  by_cases h1098 : i = 1098
  · rw [h1098]; exact accepts1098
  by_cases h1099 : i = 1099
  · rw [h1099]; exact accepts1099
  by_cases h1100 : i = 1100
  · rw [h1100]; exact accepts1100
  by_cases h1101 : i = 1101
  · rw [h1101]; exact accepts1101
  by_cases h1102 : i = 1102
  · rw [h1102]; exact accepts1102
  rw [show i = 1103 by omega]; exact accepts1103
end Erdos23Residual25D12
