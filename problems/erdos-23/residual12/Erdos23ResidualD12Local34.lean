import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets396 : Array ℕ := #[]
private def witnesses396 : ℕ × ℕ := (0, 0x0)
private theorem source396 : table11.word 396 = 0xc585192365b3 := by decide +kernel
private theorem verified396 : checkLocalExtensions 11 26 0xc585192365b3 targets396 witnesses396 = true := by
  decide +kernel
private theorem indices396 : checkTargetIndices table12 targets396 [] = true := by
  decide +kernel
private theorem accepts396 : LocalRowAccepted (table11.word 396) :=
  acceptLocalRow source396 verified396 indices396

private def targets397 : Array ℕ := #[]
private def witnesses397 : ℕ × ℕ := (0, 0x0)
private theorem source397 : table11.word 397 = 0x12585192365b3 := by decide +kernel
private theorem verified397 : checkLocalExtensions 11 26 0x12585192365b3 targets397 witnesses397 = true := by
  decide +kernel
private theorem indices397 : checkTargetIndices table12 targets397 [] = true := by
  decide +kernel
private theorem accepts397 : LocalRowAccepted (table11.word 397) :=
  acceptLocalRow source397 verified397 indices397

private def targets398 : Array ℕ := #[]
private def witnesses398 : ℕ × ℕ := (0, 0x0)
private theorem source398 : table11.word 398 = 0x44585192365b3 := by decide +kernel
private theorem verified398 : checkLocalExtensions 11 26 0x44585192365b3 targets398 witnesses398 = true := by
  decide +kernel
private theorem indices398 : checkTargetIndices table12 targets398 [] = true := by
  decide +kernel
private theorem accepts398 : LocalRowAccepted (table11.word 398) :=
  acceptLocalRow source398 verified398 indices398

private def targets399 : Array ℕ := #[]
private def witnesses399 : ℕ × ℕ := (0, 0x0)
private theorem source399 : table11.word 399 = 0xc0585192365b3 := by decide +kernel
private theorem verified399 : checkLocalExtensions 11 26 0xc0585192365b3 targets399 witnesses399 = true := by
  decide +kernel
private theorem indices399 : checkTargetIndices table12 targets399 [] = true := by
  decide +kernel
private theorem accepts399 : LocalRowAccepted (table11.word 399) :=
  acceptLocalRow source399 verified399 indices399

private def targets400 : Array ℕ := #[]
private def witnesses400 : ℕ × ℕ := (0, 0x0)
private theorem source400 : table11.word 400 = 0x140585192365b3 := by decide +kernel
private theorem verified400 : checkLocalExtensions 11 26 0x140585192365b3 targets400 witnesses400 = true := by
  decide +kernel
private theorem indices400 : checkTargetIndices table12 targets400 [] = true := by
  decide +kernel
private theorem accepts400 : LocalRowAccepted (table11.word 400) :=
  acceptLocalRow source400 verified400 indices400

private def targets401 : Array ℕ := #[0x510b0511992365b3, 0x1410b0511992365b3, 0x52144511992365b3, 0x142504511992365b3, 0x120948a21992365b3, 0x124482a21992365b3, 0x52144585192365b3, 0x91144585192365b3, 0x92144585192365b3, 0xd0144585192365b3, 0x181144585192365b3, 0x182144585192365b3, 0x190144585192365b3, 0x208944585192365b3, 0x228144585192365b3, 0x282144585192365b3, 0x284144585192365b3, 0x380144585192365b3, 0x382144585192365b3]
private def witnesses401 : ℕ × ℕ := (36, 0xba9876543210001207040000ba9876543210001107000000ba8976540213000f06040000ba8976540213001006010000ba9876543210001005080000ba9876543210000f05040000ba9876543210000e04500000ba8954760213000d04480000ba9854763210000d04410000ba8976540213000d04180000ba9876543210000d04110000986b247a3510000504090000ba9854763210000c03800000ba9876543210000c03200000ba9876543210000b03040000ba9876543210000a03020000ba8976540213000902a00000ba8954760213000802840000ba8954760213000702820000ba8976540213000802240000ba8976540213000702220000a87b05692431000402060000ba9876543210000901a00000ba9854763210000801840000ba9854763210000701820000ba9876543210000801240000ba9876543210000701220000a97b35682401000401060000ba9876543210000600a40000986b42a75301000300a2000098ab45672301000200860000a87b50964213000100580000a97b53864210000100510000a98b5476321000000049000098ab67452301000200260000a98b7654321000000019)
private theorem source401 : table11.word 401 = 0x144585192365b3 := by decide +kernel
private theorem verified401 : checkLocalExtensions 11 26 0x144585192365b3 targets401 witnesses401 = true := by
  decide +kernel
private theorem indices401 : checkTargetIndices table12 targets401 [479, 483, 503, 566, 668, 719, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944] = true := by
  decide +kernel
private theorem accepts401 : LocalRowAccepted (table11.word 401) :=
  acceptLocalRow source401 verified401 indices401

private def targets402 : Array ℕ := #[0x1500b0511992365b3, 0x3400b0511992365b3, 0x128148a21992365b3, 0x320148a21992365b3, 0x3a0148a21992365b3, 0xd0144585192365b3, 0x190144585192365b3, 0xd0340585192365b3, 0x150340585192365b3, 0x203340585192365b3, 0x204b40585192365b3, 0x20c340585192365b3, 0x300b40585192365b3, 0x301340585192365b3]
private def witnesses402 : ℕ × ℕ := (35, 0xa87b05692431000406060000ba9876543120000d06040000ba9876543210000d06020000ba9876543210000c06010000ba9753864210000b04500000ba9854763210000b04480000ba9584736210000a04410000ba9876543210000b04180000ba9786534210000a04110000ba9876543210000a04090000ba9876543210000904060000ba9584736210000803800000ba9786534210000803200000ab7593806124000603040000ab7593806214000603020000ba9876543210000802a00000ab8594706123000602840000ab8594706213000602820000ab8796504123000602240000ab8796504213000602220000a87b05692431000302060000ba9876543210000701a00000ab9584736120000501840000ab9584736210000501820000ab9786534120000501240000ab9786534210000501220000a97b35682401000201060000ab9876543120000500a40000ab9876543210000500a20000a98b45672301000200860000a87b50964213000100580000a97b53864210000000510000a98b54763210000000490000a98b67452301000200260000a98b7654321000000019)
private theorem source402 : table11.word 402 = 0x340585192365b3 := by decide +kernel
private theorem verified402 : checkLocalExtensions 11 26 0x340585192365b3 targets402 witnesses402 = true := by
  decide +kernel
private theorem indices402 : checkTargetIndices table12 targets402 [484, 485, 669, 671, 672, 935, 938, 945, 946, 947, 948, 949, 950, 951] = true := by
  decide +kernel
private theorem accepts402 : LocalRowAccepted (table11.word 402) :=
  acceptLocalRow source402 verified402 indices402

private def targets403 : Array ℕ := #[]
private def witnesses403 : ℕ × ℕ := (0, 0x0)
private theorem source403 : table11.word 403 = 0x700605192365b3 := by decide +kernel
private theorem verified403 : checkLocalExtensions 11 26 0x700605192365b3 targets403 witnesses403 = true := by
  decide +kernel
private theorem indices403 : checkTargetIndices table12 targets403 [] = true := by
  decide +kernel
private theorem accepts403 : LocalRowAccepted (table11.word 403) :=
  acceptLocalRow source403 verified403 indices403

private def targets404 : Array ℕ := #[]
private def witnesses404 : ℕ × ℕ := (0, 0x0)
private theorem source404 : table11.word 404 = 0xca25192365b3 := by decide +kernel
private theorem verified404 : checkLocalExtensions 11 26 0xca25192365b3 targets404 witnesses404 = true := by
  decide +kernel
private theorem indices404 : checkTargetIndices table12 targets404 [] = true := by
  decide +kernel
private theorem accepts404 : LocalRowAccepted (table11.word 404) :=
  acceptLocalRow source404 verified404 indices404

private def targets405 : Array ℕ := #[]
private def witnesses405 : ℕ × ℕ := (0, 0x0)
private theorem source405 : table11.word 405 = 0x22a25192365b3 := by decide +kernel
private theorem verified405 : checkLocalExtensions 11 26 0x22a25192365b3 targets405 witnesses405 = true := by
  decide +kernel
private theorem indices405 : checkTargetIndices table12 targets405 [] = true := by
  decide +kernel
private theorem accepts405 : LocalRowAccepted (table11.word 405) :=
  acceptLocalRow source405 verified405 indices405

private def targets406 : Array ℕ := #[]
private def witnesses406 : ℕ × ℕ := (0, 0x0)
private theorem source406 : table11.word 406 = 0x30a25192365b3 := by decide +kernel
private theorem verified406 : checkLocalExtensions 11 26 0x30a25192365b3 targets406 witnesses406 = true := by
  decide +kernel
private theorem indices406 : checkTargetIndices table12 targets406 [] = true := by
  decide +kernel
private theorem accepts406 : LocalRowAccepted (table11.word 406) :=
  acceptLocalRow source406 verified406 indices406

private def targets407 : Array ℕ := #[]
private def witnesses407 : ℕ × ℕ := (0, 0x0)
private theorem source407 : table11.word 407 = 0xa0a25192365b3 := by decide +kernel
private theorem verified407 : checkLocalExtensions 11 26 0xa0a25192365b3 targets407 witnesses407 = true := by
  decide +kernel
private theorem indices407 : checkTargetIndices table12 targets407 [] = true := by
  decide +kernel
private theorem accepts407 : LocalRowAccepted (table11.word 407) :=
  acceptLocalRow source407 verified407 indices407

theorem localBlock33 (i : ℕ) (hi : 396 ≤ i ∧ i < 408) :
    LocalRowAccepted (table11.word i) := by
  by_cases h396 : i = 396
  · rw [h396]; exact accepts396
  by_cases h397 : i = 397
  · rw [h397]; exact accepts397
  by_cases h398 : i = 398
  · rw [h398]; exact accepts398
  by_cases h399 : i = 399
  · rw [h399]; exact accepts399
  by_cases h400 : i = 400
  · rw [h400]; exact accepts400
  by_cases h401 : i = 401
  · rw [h401]; exact accepts401
  by_cases h402 : i = 402
  · rw [h402]; exact accepts402
  by_cases h403 : i = 403
  · rw [h403]; exact accepts403
  by_cases h404 : i = 404
  · rw [h404]; exact accepts404
  by_cases h405 : i = 405
  · rw [h405]; exact accepts405
  by_cases h406 : i = 406
  · rw [h406]; exact accepts406
  rw [show i = 407 by omega]; exact accepts407
end Erdos23Residual25D12
