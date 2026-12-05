import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets1044 : Array ℕ := #[]
private def witnesses1044 : ℕ × ℕ := (0, 0x0)
private theorem source1044 : table11.word 1044 = 0x30219ccce5b3 := by decide +kernel
private theorem verified1044 : checkLocalExtensions 11 26 0x30219ccce5b3 targets1044 witnesses1044 = true := by
  decide +kernel
private theorem indices1044 : checkTargetIndices table12 targets1044 [] = true := by
  decide +kernel
private theorem accepts1044 : LocalRowAccepted (table11.word 1044) :=
  acceptLocalRow source1044 verified1044 indices1044

private def targets1045 : Array ℕ := #[]
private def witnesses1045 : ℕ × ℕ := (0, 0x0)
private theorem source1045 : table11.word 1045 = 0x50219ccce5b3 := by decide +kernel
private theorem verified1045 : checkLocalExtensions 11 26 0x50219ccce5b3 targets1045 witnesses1045 = true := by
  decide +kernel
private theorem indices1045 : checkTargetIndices table12 targets1045 [] = true := by
  decide +kernel
private theorem accepts1045 : LocalRowAccepted (table11.word 1045) :=
  acceptLocalRow source1045 verified1045 indices1045

private def targets1046 : Array ℕ := #[]
private def witnesses1046 : ℕ × ℕ := (0, 0x0)
private theorem source1046 : table11.word 1046 = 0x90219ccce5b3 := by decide +kernel
private theorem verified1046 : checkLocalExtensions 11 26 0x90219ccce5b3 targets1046 witnesses1046 = true := by
  decide +kernel
private theorem indices1046 : checkTargetIndices table12 targets1046 [] = true := by
  decide +kernel
private theorem accepts1046 : LocalRowAccepted (table11.word 1046) :=
  acceptLocalRow source1046 verified1046 indices1046

private def targets1047 : Array ℕ := #[]
private def witnesses1047 : ℕ × ℕ := (0, 0x0)
private theorem source1047 : table11.word 1047 = 0x1010219ccce5b3 := by decide +kernel
private theorem verified1047 : checkLocalExtensions 11 26 0x1010219ccce5b3 targets1047 witnesses1047 = true := by
  decide +kernel
private theorem indices1047 : checkTargetIndices table12 targets1047 [] = true := by
  decide +kernel
private theorem accepts1047 : LocalRowAccepted (table11.word 1047) :=
  acceptLocalRow source1047 verified1047 indices1047

private def targets1048 : Array ℕ := #[]
private def witnesses1048 : ℕ × ℕ := (0, 0x0)
private theorem source1048 : table11.word 1048 = 0x2010219ccce5b3 := by decide +kernel
private theorem verified1048 : checkLocalExtensions 11 26 0x2010219ccce5b3 targets1048 witnesses1048 = true := by
  decide +kernel
private theorem indices1048 : checkTargetIndices table12 targets1048 [] = true := by
  decide +kernel
private theorem accepts1048 : LocalRowAccepted (table11.word 1048) :=
  acceptLocalRow source1048 verified1048 indices1048

private def targets1049 : Array ℕ := #[0x300a050219ccce5b3, 0x3022050219ccce5b3, 0x3402050219ccce5b3]
private def witnesses1049 : ℕ × ℕ := (7, 0xba9876543210000206800000ba9875243610000106400000ba9876243510000106200000ba9876530214000006100000ba9876540213000006080000ba9876543210000106040000ba987654321000000601)
private theorem source1049 : table11.word 1049 = 0x2050219ccce5b3 := by decide +kernel
private theorem verified1049 : checkLocalExtensions 11 26 0x2050219ccce5b3 targets1049 witnesses1049 = true := by
  decide +kernel
private theorem indices1049 : checkTargetIndices table12 targets1049 [4103, 4104, 4105] = true := by
  decide +kernel
private theorem accepts1049 : LocalRowAccepted (table11.word 1049) :=
  acceptLocalRow source1049 verified1049 indices1049

private def targets1050 : Array ℕ := #[0x300a090219ccce5b3, 0x3102090219ccce5b3, 0x3402090219ccce5b3]
private def witnesses1050 : ℕ × ℕ := (6, 0xba9876543210000206800000ba9875643210000106400000ba9876543210000106200000ba9876530214000006100000ba9876540213000006080000ba987654321000000601)
private theorem source1050 : table11.word 1050 = 0x2090219ccce5b3 := by decide +kernel
private theorem verified1050 : checkLocalExtensions 11 26 0x2090219ccce5b3 targets1050 witnesses1050 = true := by
  decide +kernel
private theorem indices1050 : checkTargetIndices table12 targets1050 [4106, 4107, 4108] = true := by
  decide +kernel
private theorem accepts1050 : LocalRowAccepted (table11.word 1050) :=
  acceptLocalRow source1050 verified1050 indices1050

private def targets1051 : Array ℕ := #[0x300b010219ccce5b3, 0x3023010219ccce5b3]
private def witnesses1051 : ℕ × ℕ := (6, 0xba9875243610000106400000ba9876243510000106200000ba9876530214000006100000ba9876540213000006080000ba9876543210000106040000ba987654321000000601)
private theorem source1051 : table11.word 1051 = 0x3010219ccce5b3 := by decide +kernel
private theorem verified1051 : checkLocalExtensions 11 26 0x3010219ccce5b3 targets1051 witnesses1051 = true := by
  decide +kernel
private theorem indices1051 : checkTargetIndices table12 targets1051 [4109, 4110] = true := by
  decide +kernel
private theorem accepts1051 : LocalRowAccepted (table11.word 1051) :=
  acceptLocalRow source1051 verified1051 indices1051

private def targets1052 : Array ℕ := #[]
private def witnesses1052 : ℕ × ℕ := (0, 0x0)
private theorem source1052 : table11.word 1052 = 0x4010219ccce5b3 := by decide +kernel
private theorem verified1052 : checkLocalExtensions 11 26 0x4010219ccce5b3 targets1052 witnesses1052 = true := by
  decide +kernel
private theorem indices1052 : checkTargetIndices table12 targets1052 [] = true := by
  decide +kernel
private theorem accepts1052 : LocalRowAccepted (table11.word 1052) :=
  acceptLocalRow source1052 verified1052 indices1052

private def targets1053 : Array ℕ := #[0x300a040619ccce5b3, 0x300a400619ccce5b3, 0x3082040919ccce5b3, 0x3042048119ccce5b3, 0x300a050219ccce5b3, 0x300a090219ccce5b3, 0x300b010219ccce5b3]
private def witnesses1053 : ℕ × ℕ := (14, 0xab9876543210000605800000ab9875243610000505400000ab9876243510000505200000ab9876543210000505040000ab9876543210000405020000a9b876530214000304900000a9b876540213000304880000a9b872143650000104600000a9b875143620000104440000a9b875243610000004420000a9b876143520000104240000a9b876243510000004220000a9b876504213000204180000a9b87654321000000406)
private theorem source1053 : table11.word 1053 = 0x4030219ccce5b3 := by decide +kernel
private theorem verified1053 : checkLocalExtensions 11 26 0x4030219ccce5b3 targets1053 witnesses1053 = true := by
  decide +kernel
private theorem indices1053 : checkTargetIndices table12 targets1053 [3335, 3338, 3410, 3919, 4103, 4106, 4109] = true := by
  decide +kernel
private theorem accepts1053 : LocalRowAccepted (table11.word 1053) :=
  acceptLocalRow source1053 verified1053 indices1053

private def targets1054 : Array ℕ := #[0x3102040619ccce5b3, 0x3202400619ccce5b3, 0x3022040919ccce5b3, 0x3022048119ccce5b3, 0x3022050219ccce5b3, 0x3102090219ccce5b3, 0x3023010219ccce5b3]
private def witnesses1054 : ℕ × ℕ := (13, 0xab9876543210000605800000ab9875243610000505400000ab9876243510000505200000ab9876543210000405020000a9b876530214000304900000a9b876540213000304880000a9b876543210000304810000a9b872143650000104600000a9b875243610000004420000a9b876243510000004220000a9b876504213000204180000a9b876534210000204110000a9b87654321000020409)
private theorem source1054 : table11.word 1054 = 0x4090219ccce5b3 := by decide +kernel
private theorem verified1054 : checkLocalExtensions 11 26 0x4090219ccce5b3 targets1054 witnesses1054 = true := by
  decide +kernel
private theorem indices1054 : checkTargetIndices table12 targets1054 [3336, 3339, 3409, 3918, 4104, 4107, 4110] = true := by
  decide +kernel
private theorem accepts1054 : LocalRowAccepted (table11.word 1054) :=
  acceptLocalRow source1054 verified1054 indices1054

private def targets1055 : Array ℕ := #[0x3402040619ccce5b3, 0x3402400619ccce5b3, 0x3402040919ccce5b3, 0x3402050219ccce5b3, 0x3402090219ccce5b3]
private def witnesses1055 : ℕ × ℕ := (13, 0xab9875243610000405400000ab9876243510000405200000ab9876543210000405040000ab9876543210000305020000a9b872143650000104600000a9b875143620000104440000a9b875243610000004420000a9b876143520000104240000a9b876243510000004220000a9b876504213000204180000a9b876534210000204110000a9b876543210000204090000a9b87654321000000406)
private theorem source1055 : table11.word 1055 = 0x5010219ccce5b3 := by decide +kernel
private theorem verified1055 : checkLocalExtensions 11 26 0x5010219ccce5b3 targets1055 witnesses1055 = true := by
  decide +kernel
private theorem indices1055 : checkTargetIndices table12 targets1055 [3337, 3340, 3411, 4105, 4108] = true := by
  decide +kernel
private theorem accepts1055 : LocalRowAccepted (table11.word 1055) :=
  acceptLocalRow source1055 verified1055 indices1055

theorem localBlock87 (i : ℕ) (hi : 1044 ≤ i ∧ i < 1056) :
    LocalRowAccepted (table11.word i) := by
  by_cases h1044 : i = 1044
  · rw [h1044]; exact accepts1044
  by_cases h1045 : i = 1045
  · rw [h1045]; exact accepts1045
  by_cases h1046 : i = 1046
  · rw [h1046]; exact accepts1046
  by_cases h1047 : i = 1047
  · rw [h1047]; exact accepts1047
  by_cases h1048 : i = 1048
  · rw [h1048]; exact accepts1048
  by_cases h1049 : i = 1049
  · rw [h1049]; exact accepts1049
  by_cases h1050 : i = 1050
  · rw [h1050]; exact accepts1050
  by_cases h1051 : i = 1051
  · rw [h1051]; exact accepts1051
  by_cases h1052 : i = 1052
  · rw [h1052]; exact accepts1052
  by_cases h1053 : i = 1053
  · rw [h1053]; exact accepts1053
  by_cases h1054 : i = 1054
  · rw [h1054]; exact accepts1054
  rw [show i = 1055 by omega]; exact accepts1055
end Erdos23Residual25D12
