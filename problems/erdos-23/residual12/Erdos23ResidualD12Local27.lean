import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets312 : Array ℕ := #[]
private def witnesses312 : ℕ × ℕ := (0, 0x0)
private theorem source312 : table11.word 312 = 0xa0a21992365b3 := by decide +kernel
private theorem verified312 : checkLocalExtensions 11 26 0xa0a21992365b3 targets312 witnesses312 = true := by
  decide +kernel
private theorem indices312 : checkTargetIndices table12 targets312 [] = true := by
  decide +kernel
private theorem accepts312 : LocalRowAccepted (table11.word 312) :=
  acceptLocalRow source312 verified312 indices312

private def targets313 : Array ℕ := #[]
private def witnesses313 : ℕ × ℕ := (0, 0x0)
private theorem source313 : table11.word 313 = 0xc0a21992365b3 := by decide +kernel
private theorem verified313 : checkLocalExtensions 11 26 0xc0a21992365b3 targets313 witnesses313 = true := by
  decide +kernel
private theorem indices313 : checkTargetIndices table12 targets313 [] = true := by
  decide +kernel
private theorem accepts313 : LocalRowAccepted (table11.word 313) :=
  acceptLocalRow source313 verified313 indices313

private def targets314 : Array ℕ := #[]
private def witnesses314 : ℕ × ℕ := (0, 0x0)
private theorem source314 : table11.word 314 = 0x104a21992365b3 := by decide +kernel
private theorem verified314 : checkLocalExtensions 11 26 0x104a21992365b3 targets314 witnesses314 = true := by
  decide +kernel
private theorem indices314 : checkTargetIndices table12 targets314 [] = true := by
  decide +kernel
private theorem accepts314 : LocalRowAccepted (table11.word 314) :=
  acceptLocalRow source314 verified314 indices314

private def targets315 : Array ℕ := #[]
private def witnesses315 : ℕ × ℕ := (0, 0x0)
private theorem source315 : table11.word 315 = 0x108a21992365b3 := by decide +kernel
private theorem verified315 : checkLocalExtensions 11 26 0x108a21992365b3 targets315 witnesses315 = true := by
  decide +kernel
private theorem indices315 : checkTargetIndices table12 targets315 [] = true := by
  decide +kernel
private theorem accepts315 : LocalRowAccepted (table11.word 315) :=
  acceptLocalRow source315 verified315 indices315

private def targets316 : Array ℕ := #[]
private def witnesses316 : ℕ × ℕ := (0, 0x0)
private theorem source316 : table11.word 316 = 0x120a21992365b3 := by decide +kernel
private theorem verified316 : checkLocalExtensions 11 26 0x120a21992365b3 targets316 witnesses316 = true := by
  decide +kernel
private theorem indices316 : checkTargetIndices table12 targets316 [] = true := by
  decide +kernel
private theorem accepts316 : LocalRowAccepted (table11.word 316) :=
  acceptLocalRow source316 verified316 indices316

private def targets317 : Array ℕ := #[0x52144191992365b3, 0x2c0a2261992365b3, 0xc2304261992365b3, 0x52144491992365b3, 0x430b0511992365b3, 0x52144511992365b3, 0xb0148a21992365b3, 0xc1148a21992365b3, 0x120948a21992365b3, 0x128148a21992365b3, 0x1a0148a21992365b3, 0x320148a21992365b3, 0x3a0148a21992365b3]
private def witnesses317 : ℕ × ℕ := (37, 0xba9876543210000c07400000b6a879243150000a07000000ba9876543210000b06400000b6a879243150000906100000b6a879240153000806080000b6a879243150000806010000b9a876543120000a05400000b9687a143520000605020000b9a876543120000904500000b9a876540123000804480000b9a87654312000080441000096b87a14052300050418000096b87a14352000050411000096b87a143520000304090000ba9876543210000a03400000ba6879243510000603040000ba9876543210000902500000ba9876540213000802480000ba9876543210000802410000a6b879240513000502180000a6b879243510000502110000a6b879243510000302090000b6a879243150000701a00000b9a876543120000701840000ba9876543210000701820000ba987654321000060160000096b17a843520000201240000a6b279843510000201220000a9b576843210000201060000896b41a75302000400a400008a6b42975301000400a200008a9b45672301000400860000a9b876540213000500580000a9b876543210000500510000a9b876543210000300490000a98b67452301000100260000a9b87654321000000019)
private theorem source317 : table11.word 317 = 0x148a21992365b3 := by decide +kernel
private theorem verified317 : checkLocalExtensions 11 26 0x148a21992365b3 targets317 witnesses317 = true := by
  decide +kernel
private theorem indices317 : checkTargetIndices table12 targets317 [212, 286, 361, 410, 478, 503, 666, 667, 668, 669, 670, 671, 672] = true := by
  decide +kernel
private theorem accepts317 : LocalRowAccepted (table11.word 317) :=
  acceptLocalRow source317 verified317 indices317

private def targets318 : Array ℕ := #[]
private def witnesses318 : ℕ × ℕ := (0, 0x0)
private theorem source318 : table11.word 318 = 0x204a21992365b3 := by decide +kernel
private theorem verified318 : checkLocalExtensions 11 26 0x204a21992365b3 targets318 witnesses318 = true := by
  decide +kernel
private theorem indices318 : checkTargetIndices table12 targets318 [] = true := by
  decide +kernel
private theorem accepts318 : LocalRowAccepted (table11.word 318) :=
  acceptLocalRow source318 verified318 indices318

private def targets319 : Array ℕ := #[]
private def witnesses319 : ℕ × ℕ := (0, 0x0)
private theorem source319 : table11.word 319 = 0x208a21992365b3 := by decide +kernel
private theorem verified319 : checkLocalExtensions 11 26 0x208a21992365b3 targets319 witnesses319 = true := by
  decide +kernel
private theorem indices319 : checkTargetIndices table12 targets319 [] = true := by
  decide +kernel
private theorem accepts319 : LocalRowAccepted (table11.word 319) :=
  acceptLocalRow source319 verified319 indices319

private def targets320 : Array ℕ := #[0x92144191992365b3, 0x10c0a2261992365b3, 0xc2244261992365b3, 0xc2304261992365b3, 0xd0304261992365b3, 0x92144491992365b3, 0x22410c511992365b3, 0x92144511992365b3, 0x92248a21992365b3, 0xb0248a21992365b3, 0xc1248a21992365b3, 0x120a48a21992365b3, 0x128248a21992365b3, 0x1a0248a21992365b3, 0x204a48a21992365b3, 0x208a48a21992365b3, 0x220a48a21992365b3, 0x228248a21992365b3, 0x241248a21992365b3, 0x248248a21992365b3, 0x320248a21992365b3, 0x320a48a21992365b3, 0x328248a21992365b3]
private def witnesses320 : ℕ × ℕ := (38, 0xba9876543210001606500000ba9876540213001506480000ba9876543210001506410000ba9876543210001406400000ba6879243510001106100000ba6879240513001006080000ba6879243510001006010000ba9876543210001304900000ba9876543210001204820000ba9876543210001104500000ba9876540213001004480000ba9876543210001004410000ba9876540213000f04180000ba9876543210000f04110000ba9876543210000e04090000ba9876543210000d03400000ba6879243510000903040000ba9876543210000c02500000ba9876540213000b02480000ba9876543210000b02410000a6b879240513000702180000a6b879243510000702110000a6b87924351000050209000069a17b243850000401a0000096a17b543820000401840000ba9876543210000a01820000ba9876543210000901600000ba98765432100008012400006ab2798431500002012200009ab57684312000020106000096a17b843520000300a40000a86b42975301000600a20000a89b45672301000600860000a9b876540213000700580000a9b876543210000700510000a9b876543210000500490000a98b67452301000100260000a9b87654321000000019)
private theorem source320 : table11.word 320 = 0x248a21992365b3 := by decide +kernel
private theorem verified320 : checkLocalExtensions 11 26 0x248a21992365b3 targets320 witnesses320 = true := by
  decide +kernel
private theorem indices320 : checkTargetIndices table12 targets320 [213, 294, 323, 361, 362, 411, 496, 504, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687] = true := by
  decide +kernel
private theorem accepts320 : LocalRowAccepted (table11.word 320) :=
  acceptLocalRow source320 verified320 indices320

private def targets321 : Array ℕ := #[]
private def witnesses321 : ℕ × ℕ := (0, 0x0)
private theorem source321 : table11.word 321 = 0x280a21992365b3 := by decide +kernel
private theorem verified321 : checkLocalExtensions 11 26 0x280a21992365b3 targets321 witnesses321 = true := by
  decide +kernel
private theorem indices321 : checkTargetIndices table12 targets321 [] = true := by
  decide +kernel
private theorem accepts321 : LocalRowAccepted (table11.word 321) :=
  acceptLocalRow source321 verified321 indices321

private def targets322 : Array ℕ := #[0xb0144191992365b3, 0x1480a2261992365b3, 0xc12c0261992365b3, 0x212304261992365b3, 0xb0144491992365b3, 0x282144491992365b3, 0x382144491992365b3, 0x23010c511992365b3, 0x30410c511992365b3, 0xb0144511992365b3, 0x282144511992365b3, 0x382144511992365b3, 0xb0148a21992365b3, 0xb0248a21992365b3, 0xb02c0a21992365b3, 0xc12c0a21992365b3, 0xc22c0a21992365b3, 0xd02c0a21992365b3, 0x120ac0a21992365b3, 0x1282c0a21992365b3, 0x1822c0a21992365b3, 0x1a02c0a21992365b3, 0x2032c0a21992365b3, 0x204ac0a21992365b3, 0x208ac0a21992365b3, 0x2412c0a21992365b3, 0x2422c0a21992365b3, 0x2482c0a21992365b3, 0x300ac0a21992365b3, 0x3022c0a21992365b3, 0x3082c0a21992365b3]
private def witnesses322 : ℕ × ℕ := (37, 0xa6b879240513000b06180000a6b879243510000b06110000ba9876543210001e06100000a6b879243510000606090000ba9876540213001c06080000ba9876543210001d06040000ba9876543210001c06010000ba9876543210001b04900000ba9876543210001a04840000ba9876543210001904820000ba9876540213001804180000ba9876543210001804110000ba9876543210001704090000ba9876543210001604060000ba9876543210001503400000ba9876543210001403040000ba9876543210001302500000ba9876540213001202480000ba9876543210001202410000a6b879240513000a02180000a6b879243510000a02110000a6b879243510000502090000ba9876543210001101a00000ba9876543210001001840000ba9876543210000f01820000ba9876543210000e01600000ab9876543210000d01240000a6b2798435100003012200009ab576843210000201060000ab9876543210000c00a40000a86b42975301000800a20000a89b45672301000700860000a9b876540213000900580000a9b876543210000900510000a9b876543210000400490000a98b67452301000100260000a9b87654321000000019)
private theorem source322 : table11.word 322 = 0x2c0a21992365b3 := by decide +kernel
private theorem verified322 : checkLocalExtensions 11 26 0x2c0a21992365b3 targets322 witnesses322 = true := by
  decide +kernel
private theorem indices322 : checkTargetIndices table12 targets322 [214, 297, 342, 370, 412, 424, 427, 498, 500, 505, 523, 528, 666, 674, 688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704] = true := by
  decide +kernel
private theorem accepts322 : LocalRowAccepted (table11.word 322) :=
  acceptLocalRow source322 verified322 indices322

private def targets323 : Array ℕ := #[]
private def witnesses323 : ℕ × ℕ := (0, 0x0)
private theorem source323 : table11.word 323 = 0x300a21992365b3 := by decide +kernel
private theorem verified323 : checkLocalExtensions 11 26 0x300a21992365b3 targets323 witnesses323 = true := by
  decide +kernel
private theorem indices323 : checkTargetIndices table12 targets323 [] = true := by
  decide +kernel
private theorem accepts323 : LocalRowAccepted (table11.word 323) :=
  acceptLocalRow source323 verified323 indices323

theorem localBlock26 (i : ℕ) (hi : 312 ≤ i ∧ i < 324) :
    LocalRowAccepted (table11.word i) := by
  by_cases h312 : i = 312
  · rw [h312]; exact accepts312
  by_cases h313 : i = 313
  · rw [h313]; exact accepts313
  by_cases h314 : i = 314
  · rw [h314]; exact accepts314
  by_cases h315 : i = 315
  · rw [h315]; exact accepts315
  by_cases h316 : i = 316
  · rw [h316]; exact accepts316
  by_cases h317 : i = 317
  · rw [h317]; exact accepts317
  by_cases h318 : i = 318
  · rw [h318]; exact accepts318
  by_cases h319 : i = 319
  · rw [h319]; exact accepts319
  by_cases h320 : i = 320
  · rw [h320]; exact accepts320
  by_cases h321 : i = 321
  · rw [h321]; exact accepts321
  by_cases h322 : i = 322
  · rw [h322]; exact accepts322
  rw [show i = 323 by omega]; exact accepts323
end Erdos23Residual25D12
