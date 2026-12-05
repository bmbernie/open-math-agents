import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets60 : Array ℕ := #[0x94f026816d0a4873, 0x3c00e01919e0499b3, 0x3c00e03119e0499b3, 0x3c00e04619e0499b3, 0x3c00e07019e0499b3]
private def witnesses60 : ℕ × ℕ := (6, 0xab9876543210000404700000a9b876543210000304460000a9b876540213000204380000a9b87654321000020431000026937a5b4810000004290000a9b87654321000010419)
private theorem source60 : table11.word 60 = 0x7007019e0499b3 := by decide +kernel
private theorem verified60 : checkLocalExtensions 11 26 0x7007019e0499b3 targets60 witnesses60 = true := by
  decide +kernel
private theorem indices60 : checkTargetIndices table12 targets60 [2, 5, 14, 19, 25] = true := by
  decide +kernel
private theorem accepts60 : LocalRowAccepted (table11.word 60) :=
  acceptLocalRow source60 verified60 indices60

private def targets61 : Array ℕ := #[0xcf047019e0499b3, 0x14f047019e0499b3, 0x18f047019e0499b3, 0x1cf047019e0499b3, 0x237047019e0499b3, 0x44f047019e0499b3, 0x837047019e0499b3, 0xa27047019e0499b3, 0xa37047019e0499b3, 0xb07047019e0499b3, 0xc27047019e0499b3, 0xc37047019e0499b3, 0x144f047019e0499b3, 0x1c27047019e0499b3]
private def witnesses61 : ℕ × ℕ := (45, 0xb83a06219547000804700000b83a06219547000704600000b23506819a47000404500000b59276a43810000904440000b80a36219547000b04380000b83a06219547000b04310000b83a06219547000604300000b83a06219547000d04290000b80a36219547000a04280000b83a06219547000a04210000b59276a43810000304190000b59276a40813000204180000b59276a43810000204110000b59276a43810000104090000ba9876543210000d03840000b23506819a47000303820000b23506819a47000103800000ba7896543210000b03060000ba7896543210000a03040000b23506817a49000203020000ba9876543210000c02890000b80a36219547000502880000b83a06219547000302860000b83a06219547000102840000b83a06219547000002820000b83a06219547000502810000ba7896543210000502090000b83a06217549000202060000ba9876543210000b01860000ba9876543210000a01840000b23506819a47000201820000ba9876543210000901600000ba9876543210000801460000ba9876543210000701440000b59276a43810000401420000ba9876543210000601060000ba9876543210000500890000b83a06219547000200860000b83a06219547000400700000ba9876543210000400460000ba9876543210000300390000ba9876540213000200380000ba9876543210000200310000ba9876543210000100290000ba987654321000000019)
private theorem source61 : table11.word 61 = 0x7047019e0499b3 := by decide +kernel
private theorem verified61 : checkLocalExtensions 11 26 0x7047019e0499b3 targets61 witnesses61 = true := by
  decide +kernel
private theorem indices61 : checkTargetIndices table12 targets61 [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] = true := by
  decide +kernel
private theorem accepts61 : LocalRowAccepted (table11.word 61) :=
  acceptLocalRow source61 verified61 indices61

private def targets62 : Array ℕ := #[]
private def witnesses62 : ℕ × ℕ := (0, 0x0)
private theorem source62 : table11.word 62 = 0x10c8619e0499b3 := by decide +kernel
private theorem verified62 : checkLocalExtensions 11 26 0x10c8619e0499b3 targets62 witnesses62 = true := by
  decide +kernel
private theorem indices62 : checkTargetIndices table12 targets62 [] = true := by
  decide +kernel
private theorem accepts62 : LocalRowAccepted (table11.word 62) :=
  acceptLocalRow source62 verified62 indices62

private def targets63 : Array ℕ := #[]
private def witnesses63 : ℕ × ℕ := (0, 0x0)
private theorem source63 : table11.word 63 = 0x1128619e0499b3 := by decide +kernel
private theorem verified63 : checkLocalExtensions 11 26 0x1128619e0499b3 targets63 witnesses63 = true := by
  decide +kernel
private theorem indices63 : checkTargetIndices table12 targets63 [] = true := by
  decide +kernel
private theorem accepts63 : LocalRowAccepted (table11.word 63) :=
  acceptLocalRow source63 verified63 indices63

private def targets64 : Array ℕ := #[0x3a01122919e0499b3]
private def witnesses64 : ℕ × ℕ := (1, 0x83a460b7295100000660)
private theorem source64 : table11.word 64 = 0x20c8619e0499b3 := by decide +kernel
private theorem verified64 : checkLocalExtensions 11 26 0x20c8619e0499b3 targets64 witnesses64 = true := by
  decide +kernel
private theorem indices64 : checkTargetIndices table12 targets64 [11] = true := by
  decide +kernel
private theorem accepts64 : LocalRowAccepted (table11.word 64) :=
  acceptLocalRow source64 verified64 indices64

private def targets65 : Array ℕ := #[0x3182848619e0499b3, 0x3183044619e0499b3]
private def witnesses65 : ℕ × ℕ := (3, 0xba98765432100000063000008a4b670392150001062800008a4b6730921500010621)
private theorem source65 : table11.word 65 = 0x2848619e0499b3 := by decide +kernel
private theorem verified65 : checkLocalExtensions 11 26 0x2848619e0499b3 targets65 witnesses65 = true := by
  decide +kernel
private theorem indices65 : checkTargetIndices table12 targets65 [23, 24] = true := by
  decide +kernel
private theorem accepts65 : LocalRowAccepted (table11.word 65) :=
  acceptLocalRow source65 verified65 indices65

private def targets66 : Array ℕ := #[0x3a010c2919e0499b3, 0x3422842919e0499b3]
private def witnesses66 : ℕ × ℕ := (3, 0x6709a58b23410001061800006739a58b2041000106110000a5b87694321000000609)
private theorem source66 : table11.word 66 = 0x2c08619e0499b3 := by decide +kernel
private theorem verified66 : checkLocalExtensions 11 26 0x2c08619e0499b3 targets66 witnesses66 = true := by
  decide +kernel
private theorem indices66 : checkTargetIndices table12 targets66 [9, 12] = true := by
  decide +kernel
private theorem accepts66 : LocalRowAccepted (table11.word 66) :=
  acceptLocalRow source66 verified66 indices66

private def targets67 : Array ℕ := #[0x3c00e03119e0499b3]
private def witnesses67 : ℕ × ℕ := (1, 0x834a0621b95700000660)
private theorem source67 : table11.word 67 = 0x3048619e0499b3 := by decide +kernel
private theorem verified67 : checkLocalExtensions 11 26 0x3048619e0499b3 targets67 witnesses67 = true := by
  decide +kernel
private theorem indices67 : checkTargetIndices table12 targets67 [14] = true := by
  decide +kernel
private theorem accepts67 : LocalRowAccepted (table11.word 67) :=
  acceptLocalRow source67 verified67 indices67

private def targets68 : Array ℕ := #[0x3182848619e0499b3]
private def witnesses68 : ℕ × ℕ := (2, 0xab9876543120000005440000ab987654321000000542)
private theorem source68 : table11.word 68 = 0x4608619e0499b3 := by decide +kernel
private theorem verified68 : checkLocalExtensions 11 26 0x4608619e0499b3 targets68 witnesses68 = true := by
  decide +kernel
private theorem indices68 : checkTargetIndices table12 targets68 [23] = true := by
  decide +kernel
private theorem accepts68 : LocalRowAccepted (table11.word 68) :=
  acceptLocalRow source68 verified68 indices68

private def targets69 : Array ℕ := #[0x3a01122919e0499b3, 0x3c00e03119e0499b3]
private def witnesses69 : ℕ × ℕ := (3, 0x834b0612a957000105840000834b0621a95700010582000083b460a7295100000506)
private theorem source69 : table11.word 69 = 0x4c08619e0499b3 := by decide +kernel
private theorem verified69 : checkLocalExtensions 11 26 0x4c08619e0499b3 targets69 witnesses69 = true := by
  decide +kernel
private theorem indices69 : checkTargetIndices table12 targets69 [11, 14] = true := by
  decide +kernel
private theorem accepts69 : LocalRowAccepted (table11.word 69) :=
  acceptLocalRow source69 verified69 indices69

private def targets70 : Array ℕ := #[0x39010c4619e0499b3]
private def witnesses70 : ℕ × ℕ := (1, 0xa9b87654321000000446)
private theorem source70 : table11.word 70 = 0x6408619e0499b3 := by decide +kernel
private theorem verified70 : checkLocalExtensions 11 26 0x6408619e0499b3 targets70 witnesses70 = true := by
  decide +kernel
private theorem indices70 : checkTargetIndices table12 targets70 [20] = true := by
  decide +kernel
private theorem accepts70 : LocalRowAccepted (table11.word 70) :=
  acceptLocalRow source70 verified70 indices70

private def targets71 : Array ℕ := #[0xcec08619e0499b3, 0x14ec08619e0499b3, 0x18ec08619e0499b3, 0x1cec08619e0499b3, 0x236c08619e0499b3, 0x386c08619e0499b3, 0x436c08619e0499b3, 0x44ec08619e0499b3, 0xa16c08619e0499b3, 0xa36c08619e0499b3, 0xb06c08619e0499b3, 0xc16c08619e0499b3, 0xc36c08619e0499b3, 0x114ec08619e0499b3, 0x1306c08619e0499b3, 0x1386c08619e0499b3, 0x1b06c08619e0499b3]
private def witnesses71 : ℕ × ℕ := (44, 0x952a4718b306001004890000b6078a349215000a04880000b6378a049215000904860000b6378a049125000804840000b6378a049215000804820000b6378a049215000a04810000b6378a049215000f04190000b6078a349215000504180000b6378a049215000504110000b6378a049215000e04090000b6378a049215000404060000ba9876543210001003600000ba5876943210000a03400000b6378a049215000703200000ba9876543210000f02700000ba9876543210000e02600000ba5876943210000502500000b6078a349215000302380000b6378a049215000302310000b6378a049215000002300000ba9876543210000d02290000b6078a349215000102280000b6378a049215000102210000ba5876943210000302190000ba5876940213000202180000ba5876943210000202110000ba5876943210000102090000ba9876543210000c01860000ba9876543120000b01840000ba9876543210000b01820000ba9876543210000a01600000ba9876543210000901460000ba9876543120000801440000ba9876543210000801420000b6378a049215000601060000ba9876543210000700890000ba9876543210000600860000ba9876543210000500700000ba9876543210000400460000ba9876543210000300390000ba9876540213000200380000ba9876543210000200310000ba9876543210000100290000ba987654321000000019)
private theorem source71 : table11.word 71 = 0x6c08619e0499b3 := by decide +kernel
private theorem verified71 : checkLocalExtensions 11 26 0x6c08619e0499b3 targets71 witnesses71 = true := by
  decide +kernel
private theorem indices71 : checkTargetIndices table12 targets71 [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] = true := by
  decide +kernel
private theorem accepts71 : LocalRowAccepted (table11.word 71) :=
  acceptLocalRow source71 verified71 indices71

theorem localBlock5 (i : ℕ) (hi : 60 ≤ i ∧ i < 72) :
    LocalRowAccepted (table11.word i) := by
  by_cases h60 : i = 60
  · rw [h60]; exact accepts60
  by_cases h61 : i = 61
  · rw [h61]; exact accepts61
  by_cases h62 : i = 62
  · rw [h62]; exact accepts62
  by_cases h63 : i = 63
  · rw [h63]; exact accepts63
  by_cases h64 : i = 64
  · rw [h64]; exact accepts64
  by_cases h65 : i = 65
  · rw [h65]; exact accepts65
  by_cases h66 : i = 66
  · rw [h66]; exact accepts66
  by_cases h67 : i = 67
  · rw [h67]; exact accepts67
  by_cases h68 : i = 68
  · rw [h68]; exact accepts68
  by_cases h69 : i = 69
  · rw [h69]; exact accepts69
  by_cases h70 : i = 70
  · rw [h70]; exact accepts70
  rw [show i = 71 by omega]; exact accepts71
end Erdos23Residual25D12
