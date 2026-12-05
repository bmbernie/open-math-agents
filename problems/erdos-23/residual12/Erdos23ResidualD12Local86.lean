import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets1020 : Array ℕ := #[0x326022206ccce5b3, 0x326802206ccce5b3, 0x3801108119ccce5b3]
private def witnesses1020 : ℕ × ℕ := (6, 0xba98765432100002070000008ba9543210760000064000008ba9643210750000062000008ba9643520710001061000008ba9643510720000060400008ba96435207100000602)
private theorem source1020 : table11.word 1020 = 0x1108119ccce5b3 := by decide +kernel
private theorem verified1020 : checkLocalExtensions 11 26 0x1108119ccce5b3 targets1020 witnesses1020 = true := by
  decide +kernel
private theorem indices1020 : checkTargetIndices table12 targets1020 [3059, 3073, 3917] = true := by
  decide +kernel
private theorem accepts1020 : LocalRowAccepted (table11.word 1020) :=
  acceptLocalRow source1020 verified1020 indices1020

private def targets1021 : Array ℕ := #[]
private def witnesses1021 : ℕ × ℕ := (0, 0x0)
private theorem source1021 : table11.word 1021 = 0x2008119ccce5b3 := by decide +kernel
private theorem verified1021 : checkLocalExtensions 11 26 0x2008119ccce5b3 targets1021 witnesses1021 = true := by
  decide +kernel
private theorem indices1021 : checkTargetIndices table12 targets1021 [] = true := by
  decide +kernel
private theorem accepts1021 : LocalRowAccepted (table11.word 1021) :=
  acceptLocalRow source1021 verified1021 indices1021

private def targets1022 : Array ℕ := #[0x3022048119ccce5b3, 0x3042048119ccce5b3]
private def witnesses1022 : ℕ × ℕ := (5, 0xba9875243610000006400000ba9876243510000006200000ba9876534210000106100000ba9876543210000106080000ba987654321000000604)
private theorem source1022 : table11.word 1022 = 0x2048119ccce5b3 := by decide +kernel
private theorem verified1022 : checkLocalExtensions 11 26 0x2048119ccce5b3 targets1022 witnesses1022 = true := by
  decide +kernel
private theorem indices1022 : checkTargetIndices table12 targets1022 [3918, 3919] = true := by
  decide +kernel
private theorem accepts1022 : LocalRowAccepted (table11.word 1022) :=
  acceptLocalRow source1022 verified1022 indices1022

private def targets1023 : Array ℕ := #[0x3013008119ccce5b3, 0x3043008119ccce5b3]
private def witnesses1023 : ℕ × ℕ := (6, 0xba9875243160000006400000ba9876243150000006200000ba9876534210000106100000ba9876543210000106080000ba9876543120000006040000ba987654321000000602)
private theorem source1023 : table11.word 1023 = 0x3008119ccce5b3 := by decide +kernel
private theorem verified1023 : checkLocalExtensions 11 26 0x3008119ccce5b3 targets1023 witnesses1023 = true := by
  decide +kernel
private theorem indices1023 : checkTargetIndices table12 targets1023 [3920, 3921] = true := by
  decide +kernel
private theorem accepts1023 : LocalRowAccepted (table11.word 1023) :=
  acceptLocalRow source1023 verified1023 indices1023

private def targets1024 : Array ℕ := #[]
private def witnesses1024 : ℕ × ℕ := (0, 0x0)
private theorem source1024 : table11.word 1024 = 0x4008119ccce5b3 := by decide +kernel
private theorem verified1024 : checkLocalExtensions 11 26 0x4008119ccce5b3 targets1024 witnesses1024 = true := by
  decide +kernel
private theorem indices1024 : checkTargetIndices table12 targets1024 [] = true := by
  decide +kernel
private theorem accepts1024 : LocalRowAccepted (table11.word 1024) :=
  acceptLocalRow source1024 verified1024 indices1024

private def targets1025 : Array ℕ := #[0x316020606ccce5b3, 0x316200906ccce5b3, 0x236022206ccce5b3, 0x326022206ccce5b3, 0x136026006ccce5b3, 0x3022048119ccce5b3, 0x3013008119ccce5b3]
private def witnesses1025 : ℕ × ℕ := (13, 0xab9876543210000605800000ab9875243160000505400000ab9876243150000505200000ab98765431200005050400008ab9634520710003049000008ab9643520710003048800008ab9643527010000048100008ab9243167050001046000008ab9543167020001044400008ab9643157020001042400008a9b670524310004041800008a9b637524010002041100008a9b6475230100020409)
private theorem source1025 : table11.word 1025 = 0x4048119ccce5b3 := by decide +kernel
private theorem verified1025 : checkLocalExtensions 11 26 0x4048119ccce5b3 targets1025 witnesses1025 = true := by
  decide +kernel
private theorem indices1025 : checkTargetIndices table12 targets1025 [3013, 3038, 3058, 3059, 3079, 3918, 3920] = true := by
  decide +kernel
private theorem accepts1025 : LocalRowAccepted (table11.word 1025) :=
  acceptLocalRow source1025 verified1025 indices1025

private def targets1026 : Array ℕ := #[0x316400606ccce5b3, 0x48e200906ccce5b3, 0x236802206ccce5b3, 0x326802206ccce5b3, 0x3042048119ccce5b3, 0x3043008119ccce5b3]
private def witnesses1026 : ℕ × ℕ := (14, 0xab9876543210000505800000ab9875243160000405400000ab9876243150000405200000ab9876543120000405040000ab98765432100004050200008ab9634520710003049000008ab9643527010000048100008a9b421376500001046000008a9b451376200001044400008a9b452376100001044200008a9b461375200001042400008a9b462375100001042200008a9b637524010002041100008a9b4653721000010406)
private theorem source1026 : table11.word 1026 = 0x4108119ccce5b3 := by decide +kernel
private theorem verified1026 : checkLocalExtensions 11 26 0x4108119ccce5b3 targets1026 witnesses1026 = true := by
  decide +kernel
private theorem indices1026 : checkTargetIndices table12 targets1026 [3028, 3040, 3072, 3073, 3919, 3921] = true := by
  decide +kernel
private theorem accepts1026 : LocalRowAccepted (table11.word 1026) :=
  acceptLocalRow source1026 verified1026 indices1026

private def targets1027 : Array ℕ := #[0x3801020619ccce5b3, 0x3801020919ccce5b3, 0x3801200919ccce5b3, 0x3801028119ccce5b3, 0x3801108119ccce5b3]
private def witnesses1027 : ℕ × ℕ := (12, 0xab9876534210000404900000ab9876543210000404880000ab9876543210000304810000a9b872143650000004600000a9b875143620000004440000a9b875243610000004420000a9b876143520000004240000a9b876243510000004220000a9b876504213000204180000a9b876534210000104110000a9b876543210000104090000a9b87654321000000406)
private theorem source1027 : table11.word 1027 = 0x6008119ccce5b3 := by decide +kernel
private theorem verified1027 : checkLocalExtensions 11 26 0x6008119ccce5b3 targets1027 witnesses1027 = true := by
  decide +kernel
private theorem indices1027 : checkTargetIndices table12 targets1027 [3334, 3407, 3408, 3916, 3917] = true := by
  decide +kernel
private theorem accepts1027 : LocalRowAccepted (table11.word 1027) :=
  acceptLocalRow source1027 verified1027 indices1027

private def targets1028 : Array ℕ := #[0x2808c50906ccce5b3, 0x2880c50906ccce5b3, 0x30084d6006ccce5b3, 0x240e400619ccce5b3, 0x240e040919ccce5b3, 0x2486040919ccce5b3, 0x2811021919ccce5b3, 0x3008842619ccce5b3, 0x3400842619ccce5b3, 0x36048119ccce5b3, 0x4e048119ccce5b3, 0xc6048119ccce5b3, 0x126048119ccce5b3, 0x40e048119ccce5b3, 0x446048119ccce5b3, 0x44e048119ccce5b3, 0x4c6048119ccce5b3, 0x816048119ccce5b3, 0x826048119ccce5b3, 0x836048119ccce5b3, 0x926048119ccce5b3, 0xc06048119ccce5b3, 0x1016048119ccce5b3, 0x1026048119ccce5b3, 0x1046048119ccce5b3, 0x1806048119ccce5b3, 0x1816048119ccce5b3, 0x1826048119ccce5b3, 0x200e048119ccce5b3, 0x2026048119ccce5b3, 0x2046048119ccce5b3, 0x2406048119ccce5b3, 0x240e048119ccce5b3, 0x2446048119ccce5b3]
private def witnesses1028 : ℕ × ℕ := (65, 0xba9876534210002104900000ba9876543210002104880000ba9876543210002004810000ba9876543210001f048000009ab8721436500003046000009ab875143620000304440000ba9875243610001d044000009ab876143520000304240000ba9876243510001d042000009ab8765042130005041800009ab876534210000404110000ba9876534210001e041000009ab876543210000404090000ba9876543210001e04080000ba9876543210001d04040000ba9876543210001c04010000ba9875243610001b03400000ba9876243510001b03200000ba9876543210001b03040000ba9876543210001a03020000ba9876543210001903000000a8b924316705000102600000a8b954316702000102440000a8b954326701000002420000ba9875243610001702400000a8b964315702000102240000a8b964325701000002220000ba9876243510001702200000a89b67052431000202180000ba9876534210001802100000ba9876543210001802080000a8b964352701000002060000ba9876543210001702040000ba9876543210001602020000ba9876543210001501800000ba9872643510001401600000ba9875643210001401440000ba9875243610001301420000ba9875243610001201400000ba9876543210001401240000ba9876243510001301220000ba9876243510001201200000ba9876543210001301060000ba9876543210001201040000ba9876543210001101020000ba9876543210001000980000ba9876534210000f00910000ba9876534210000e00900000ba9876543210000f00890000ba9876543210000e00880000ba9876543210000d00810000a98b17465302000800640000a98b27465301000700620000ba9872643510000c00600000a98b57462301000700460000ba9875643210000c00440000ba9875243610000900420000a98b67452301000700260000ba9876543210000c00240000ba9876243510000900220000a9b876543210000600190000ba9876543210000b00180000ba9876534210000a00110000ba9876543210000a00090000ba987654321000090006)
private theorem source1028 : table11.word 1028 = 0x6048119ccce5b3 := by decide +kernel
private theorem verified1028 : checkLocalExtensions 11 26 0x6048119ccce5b3 targets1028 witnesses1028 = true := by
  decide +kernel
private theorem indices1028 : checkTargetIndices table12 targets1028 [3168, 3169, 3313, 3377, 3444, 3445, 3551, 3740, 3741, 3922, 3923, 3924, 3925, 3926, 3927, 3928, 3929, 3930, 3931, 3932, 3933, 3934, 3935, 3936, 3937, 3938, 3939, 3940, 3941, 3942, 3943, 3944, 3945, 3946] = true := by
  decide +kernel
private theorem accepts1028 : LocalRowAccepted (table11.word 1028) :=
  acceptLocalRow source1028 verified1028 indices1028

private def targets1029 : Array ℕ := #[]
private def witnesses1029 : ℕ × ℕ := (0, 0x0)
private theorem source1029 : table11.word 1029 = 0x8919ccce5b3 := by decide +kernel
private theorem verified1029 : checkLocalExtensions 11 26 0x8919ccce5b3 targets1029 witnesses1029 = true := by
  decide +kernel
private theorem indices1029 : checkTargetIndices table12 targets1029 [] = true := by
  decide +kernel
private theorem accepts1029 : LocalRowAccepted (table11.word 1029) :=
  acceptLocalRow source1029 verified1029 indices1029

private def targets1030 : Array ℕ := #[]
private def witnesses1030 : ℕ × ℕ := (0, 0x0)
private theorem source1030 : table11.word 1030 = 0x28919ccce5b3 := by decide +kernel
private theorem verified1030 : checkLocalExtensions 11 26 0x28919ccce5b3 targets1030 witnesses1030 = true := by
  decide +kernel
private theorem indices1030 : checkTargetIndices table12 targets1030 [] = true := by
  decide +kernel
private theorem accepts1030 : LocalRowAccepted (table11.word 1030) :=
  acceptLocalRow source1030 verified1030 indices1030

private def targets1031 : Array ℕ := #[]
private def witnesses1031 : ℕ × ℕ := (0, 0x0)
private theorem source1031 : table11.word 1031 = 0x48919ccce5b3 := by decide +kernel
private theorem verified1031 : checkLocalExtensions 11 26 0x48919ccce5b3 targets1031 witnesses1031 = true := by
  decide +kernel
private theorem indices1031 : checkTargetIndices table12 targets1031 [] = true := by
  decide +kernel
private theorem accepts1031 : LocalRowAccepted (table11.word 1031) :=
  acceptLocalRow source1031 verified1031 indices1031

theorem localBlock85 (i : ℕ) (hi : 1020 ≤ i ∧ i < 1032) :
    LocalRowAccepted (table11.word i) := by
  by_cases h1020 : i = 1020
  · rw [h1020]; exact accepts1020
  by_cases h1021 : i = 1021
  · rw [h1021]; exact accepts1021
  by_cases h1022 : i = 1022
  · rw [h1022]; exact accepts1022
  by_cases h1023 : i = 1023
  · rw [h1023]; exact accepts1023
  by_cases h1024 : i = 1024
  · rw [h1024]; exact accepts1024
  by_cases h1025 : i = 1025
  · rw [h1025]; exact accepts1025
  by_cases h1026 : i = 1026
  · rw [h1026]; exact accepts1026
  by_cases h1027 : i = 1027
  · rw [h1027]; exact accepts1027
  by_cases h1028 : i = 1028
  · rw [h1028]; exact accepts1028
  by_cases h1029 : i = 1029
  · rw [h1029]; exact accepts1029
  by_cases h1030 : i = 1030
  · rw [h1030]; exact accepts1030
  rw [show i = 1031 by omega]; exact accepts1031
end Erdos23Residual25D12
