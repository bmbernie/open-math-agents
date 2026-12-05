import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets336 : Array ℕ := #[]
private def witnesses336 : ℕ × ℕ := (0, 0x0)
private theorem source336 : table11.word 336 = 0xa1221992365b3 := by decide +kernel
private theorem verified336 : checkLocalExtensions 11 26 0xa1221992365b3 targets336 witnesses336 = true := by
  decide +kernel
private theorem indices336 : checkTargetIndices table12 targets336 [] = true := by
  decide +kernel
private theorem accepts336 : LocalRowAccepted (table11.word 336) :=
  acceptLocalRow source336 verified336 indices336

private def targets337 : Array ℕ := #[]
private def witnesses337 : ℕ × ℕ := (0, 0x0)
private theorem source337 : table11.word 337 = 0xc1221992365b3 := by decide +kernel
private theorem verified337 : checkLocalExtensions 11 26 0xc1221992365b3 targets337 witnesses337 = true := by
  decide +kernel
private theorem indices337 : checkTargetIndices table12 targets337 [] = true := by
  decide +kernel
private theorem accepts337 : LocalRowAccepted (table11.word 337) :=
  acceptLocalRow source337 verified337 indices337

private def targets338 : Array ℕ := #[]
private def witnesses338 : ℕ × ℕ := (0, 0x0)
private theorem source338 : table11.word 338 = 0x105221992365b3 := by decide +kernel
private theorem verified338 : checkLocalExtensions 11 26 0x105221992365b3 targets338 witnesses338 = true := by
  decide +kernel
private theorem indices338 : checkTargetIndices table12 targets338 [] = true := by
  decide +kernel
private theorem accepts338 : LocalRowAccepted (table11.word 338) :=
  acceptLocalRow source338 verified338 indices338

private def targets339 : Array ℕ := #[]
private def witnesses339 : ℕ × ℕ := (0, 0x0)
private theorem source339 : table11.word 339 = 0x109221992365b3 := by decide +kernel
private theorem verified339 : checkLocalExtensions 11 26 0x109221992365b3 targets339 witnesses339 = true := by
  decide +kernel
private theorem indices339 : checkTargetIndices table12 targets339 [] = true := by
  decide +kernel
private theorem accepts339 : LocalRowAccepted (table11.word 339) :=
  acceptLocalRow source339 verified339 indices339

private def targets340 : Array ℕ := #[]
private def witnesses340 : ℕ × ℕ := (0, 0x0)
private theorem source340 : table11.word 340 = 0x121221992365b3 := by decide +kernel
private theorem verified340 : checkLocalExtensions 11 26 0x121221992365b3 targets340 witnesses340 = true := by
  decide +kernel
private theorem indices340 : checkTargetIndices table12 targets340 [] = true := by
  decide +kernel
private theorem accepts340 : LocalRowAccepted (table11.word 340) :=
  acceptLocalRow source340 verified340 indices340

private def targets341 : Array ℕ := #[]
private def witnesses341 : ℕ × ℕ := (0, 0x0)
private theorem source341 : table11.word 341 = 0x141221992365b3 := by decide +kernel
private theorem verified341 : checkLocalExtensions 11 26 0x141221992365b3 targets341 witnesses341 = true := by
  decide +kernel
private theorem indices341 : checkTargetIndices table12 targets341 [] = true := by
  decide +kernel
private theorem accepts341 : LocalRowAccepted (table11.word 341) :=
  acceptLocalRow source341 verified341 indices341

private def targets342 : Array ℕ := #[]
private def witnesses342 : ℕ × ℕ := (0, 0x0)
private theorem source342 : table11.word 342 = 0x241221992365b3 := by decide +kernel
private theorem verified342 : checkLocalExtensions 11 26 0x241221992365b3 targets342 witnesses342 = true := by
  decide +kernel
private theorem indices342 : checkTargetIndices table12 targets342 [] = true := by
  decide +kernel
private theorem accepts342 : LocalRowAccepted (table11.word 342) :=
  acceptLocalRow source342 verified342 indices342

private def targets343 : Array ℕ := #[0x22084c191992365b3, 0x22804c191992365b3, 0x91244191992365b3, 0x91244261992365b3, 0x91244491992365b3, 0x91244511992365b3, 0x91244861992365b3, 0x92248a21992365b3, 0x91245221992365b3, 0x92245221992365b3, 0xb0245221992365b3, 0x104a45221992365b3, 0x108a45221992365b3, 0x120a45221992365b3, 0x128245221992365b3, 0x142245221992365b3, 0x148245221992365b3, 0x300a45221992365b3, 0x302245221992365b3, 0x308245221992365b3, 0x320245221992365b3, 0x340245221992365b3]
private def witnesses343 : ℕ × ℕ := (37, 0xba9876543210001506800000ba9876543210001406400000ba9876543210001306100000ba9876540213001106080000ba9876543210001206040000ba9876543210001106010000b9a876543210001004900000b9a876543210000f04840000b9a876543210000e04500000b9a876540213000d04480000b9a876543210000d04410000b9a876540213000c04180000b9a876543210000c04110000b9a876543210000b04090000ba9876543210001002900000ba9876543210000f02840000ba9876543210000e02500000ba9876540213000d02480000ba9876543210000d02410000ba9876540213000c02180000ba9876543210000c02110000ba9876543210000b0209000062a9b7418305000101a00000a9b57684312000070184000062a9b7458301000001820000ba9876543210000a01600000ba9876543210000901240000ba9876543210000801220000a9b576843210000301060000a9b876543120000700a4000062a9b7485301000000a20000a9b876543210000600860000a9b876540213000500580000a9b876543210000500510000a9b876543210000400490000a9b876543210000300260000a9b87654321000020019)
private theorem source343 : table11.word 343 = 0x245221992365b3 := by decide +kernel
private theorem verified343 : checkLocalExtensions 11 26 0x245221992365b3 targets343 witnesses343 = true := by
  decide +kernel
private theorem indices343 : checkTargetIndices table12 targets343 [177, 178, 225, 319, 429, 529, 610, 673, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762] = true := by
  decide +kernel
private theorem accepts343 : LocalRowAccepted (table11.word 343) :=
  acceptLocalRow source343 verified343 indices343

private def targets344 : Array ℕ := #[0x92244191992365b3, 0xd020c261992365b3, 0x92244261992365b3, 0xc2244261992365b3, 0x92244491992365b3, 0x92244511992365b3, 0x92244861992365b3, 0x92245221992365b3, 0xb0249221992365b3, 0x104a49221992365b3, 0x108a49221992365b3, 0x120a49221992365b3, 0x128249221992365b3, 0x142249221992365b3, 0x148249221992365b3, 0x300a49221992365b3, 0x308249221992365b3, 0x320249221992365b3, 0x340249221992365b3]
private def witnesses344 : ℕ × ℕ := (36, 0xba9876543210001206800000ba9876543210001106400000ba9876543210001006100000ba9876540213000f06080000ba9876543210000f06010000b9a876543120000e04900000b9a876543120000d04820000b9a876543120000c04500000b9a876540123000b04480000b9a876543120000b04410000b9a876540123000a04180000b9a876543120000a04110000b9a876543120000904090000ba9876543210000e02900000ba9876543210000d02840000ba9876543210000c02500000ba9876540213000b02480000ba9876543210000b02410000ba9876540213000a02180000ba9876543210000a02110000ba98765432100009020900006a927b143850000101a0000069a17b5432800003018400006a927b543180000301820000ba98765432100008016000009ba876543120000701240000ab9876543210000701220000a9b57684321000020106000069a17b843250000300a400006a927b843150000300a20000a9b876543210000600860000a9b876540213000500580000a9b876543210000500510000a9b876543210000400490000a9b876543210000200260000a9b87654321000000019)
private theorem source344 : table11.word 344 = 0x249221992365b3 := by decide +kernel
private theorem verified344 : checkLocalExtensions 11 26 0x249221992365b3 targets344 witnesses344 = true := by
  decide +kernel
private theorem indices344 : checkTargetIndices table12 targets344 [226, 307, 320, 323, 430, 530, 611, 750, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773] = true := by
  decide +kernel
private theorem accepts344 : LocalRowAccepted (table11.word 344) :=
  acceptLocalRow source344 verified344 indices344

private def targets345 : Array ℕ := #[0x1cec08619e0499b3, 0xb0244191992365b3, 0xb0244261992365b3, 0x204ac0261992365b3, 0x208ac0261992365b3, 0x212304261992365b3, 0x203340261992365b3, 0xb0244491992365b3, 0xb0244511992365b3, 0xb0244861992365b3, 0xb0248a21992365b3, 0xb0245221992365b3, 0xb0249221992365b3, 0xb02c1221992365b3, 0x104ac1221992365b3, 0x108ac1221992365b3, 0x120ac1221992365b3, 0x1282c1221992365b3, 0x1422c1221992365b3, 0x1482c1221992365b3, 0x2032c1221992365b3, 0x2412c1221992365b3, 0x2422c1221992365b3, 0x2482c1221992365b3, 0x300ac1221992365b3, 0x3022c1221992365b3, 0x3082c1221992365b3, 0x3402c1221992365b3, 0x3482c1221992365b3]
private def witnesses345 : ℕ × ℕ := (37, 0xba9876543210001c069000004b796a218305000006840000ba9876543210001b06800000ba9876543210001a06100000ba9876540213001806080000ba9876543210001906040000ba9876543210001806010000ba9876543210001704900000ba9876543210001604840000ba98765432100015048200007692ba1048530004041800007692ba1348500004041100007692ba143850000304090000ba9876543210001404060000ba9876543210001302900000ba9876543210001202840000ba9876543210001102500000ba9876540213001002480000ba9876543210001002410000ba9876540213000f02180000ba9876543210000f02110000ba9876543210000e02090000a6927b143850000601a00000a9b576843120000a01840000a6927b543810000501820000ba9876543210000d01600000ab9876543210000c01240000ab9876543210000b01220000a9b576843210000201060000a9b876543120000a00a40000a6927b843510000500a20000a9b876543210000900860000a9b876540213000800580000a9b876543210000800510000a9b876543210000700490000a9b876543210000200260000a9b87654321000010019)
private theorem source345 : table11.word 345 = 0x2c1221992365b3 := by decide +kernel
private theorem verified345 : checkLocalExtensions 11 26 0x2c1221992365b3 targets345 witnesses345 = true := by
  decide +kernel
private theorem indices345 : checkTargetIndices table12 targets345 [47, 227, 321, 351, 352, 370, 382, 431, 531, 612, 674, 751, 763, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789] = true := by
  decide +kernel
private theorem accepts345 : LocalRowAccepted (table11.word 345) :=
  acceptLocalRow source345 verified345 indices345

private def targets346 : Array ℕ := #[]
private def witnesses346 : ℕ × ℕ := (0, 0x0)
private theorem source346 : table11.word 346 = 0x403221992365b3 := by decide +kernel
private theorem verified346 : checkLocalExtensions 11 26 0x403221992365b3 targets346 witnesses346 = true := by
  decide +kernel
private theorem indices346 : checkTargetIndices table12 targets346 [] = true := by
  decide +kernel
private theorem accepts346 : LocalRowAccepted (table11.word 346) :=
  acceptLocalRow source346 verified346 indices346

private def targets347 : Array ℕ := #[]
private def witnesses347 : ℕ × ℕ := (0, 0x0)
private theorem source347 : table11.word 347 = 0x409221992365b3 := by decide +kernel
private theorem verified347 : checkLocalExtensions 11 26 0x409221992365b3 targets347 witnesses347 = true := by
  decide +kernel
private theorem indices347 : checkTargetIndices table12 targets347 [] = true := by
  decide +kernel
private theorem accepts347 : LocalRowAccepted (table11.word 347) :=
  acceptLocalRow source347 verified347 indices347

theorem localBlock28 (i : ℕ) (hi : 336 ≤ i ∧ i < 348) :
    LocalRowAccepted (table11.word i) := by
  by_cases h336 : i = 336
  · rw [h336]; exact accepts336
  by_cases h337 : i = 337
  · rw [h337]; exact accepts337
  by_cases h338 : i = 338
  · rw [h338]; exact accepts338
  by_cases h339 : i = 339
  · rw [h339]; exact accepts339
  by_cases h340 : i = 340
  · rw [h340]; exact accepts340
  by_cases h341 : i = 341
  · rw [h341]; exact accepts341
  by_cases h342 : i = 342
  · rw [h342]; exact accepts342
  by_cases h343 : i = 343
  · rw [h343]; exact accepts343
  by_cases h344 : i = 344
  · rw [h344]; exact accepts344
  by_cases h345 : i = 345
  · rw [h345]; exact accepts345
  by_cases h346 : i = 346
  · rw [h346]; exact accepts346
  rw [show i = 347 by omega]; exact accepts347
end Erdos23Residual25D12
