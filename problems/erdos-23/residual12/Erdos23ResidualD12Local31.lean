import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets360 : Array ℕ := #[]
private def witnesses360 : ℕ × ℕ := (0, 0x0)
private theorem source360 : table11.word 360 = 0x45601992365b3 := by decide +kernel
private theorem verified360 : checkLocalExtensions 11 26 0x45601992365b3 targets360 witnesses360 = true := by
  decide +kernel
private theorem indices360 : checkTargetIndices table12 targets360 [] = true := by
  decide +kernel
private theorem accepts360 : LocalRowAccepted (table11.word 360) :=
  acceptLocalRow source360 verified360 indices360

private def targets361 : Array ℕ := #[]
private def witnesses361 : ℕ × ℕ := (0, 0x0)
private theorem source361 : table11.word 361 = 0x83601992365b3 := by decide +kernel
private theorem verified361 : checkLocalExtensions 11 26 0x83601992365b3 targets361 witnesses361 = true := by
  decide +kernel
private theorem indices361 : checkTargetIndices table12 targets361 [] = true := by
  decide +kernel
private theorem accepts361 : LocalRowAccepted (table11.word 361) :=
  acceptLocalRow source361 verified361 indices361

private def targets362 : Array ℕ := #[]
private def witnesses362 : ℕ × ℕ := (0, 0x0)
private theorem source362 : table11.word 362 = 0xa1601992365b3 := by decide +kernel
private theorem verified362 : checkLocalExtensions 11 26 0xa1601992365b3 targets362 witnesses362 = true := by
  decide +kernel
private theorem indices362 : checkTargetIndices table12 targets362 [] = true := by
  decide +kernel
private theorem accepts362 : LocalRowAccepted (table11.word 362) :=
  acceptLocalRow source362 verified362 indices362

private def targets363 : Array ℕ := #[]
private def witnesses363 : ℕ × ℕ := (0, 0x0)
private theorem source363 : table11.word 363 = 0xc1601992365b3 := by decide +kernel
private theorem verified363 : checkLocalExtensions 11 26 0xc1601992365b3 targets363 witnesses363 = true := by
  decide +kernel
private theorem indices363 : checkTargetIndices table12 targets363 [] = true := by
  decide +kernel
private theorem accepts363 : LocalRowAccepted (table11.word 363) :=
  acceptLocalRow source363 verified363 indices363

private def targets364 : Array ℕ := #[]
private def witnesses364 : ℕ × ℕ := (0, 0x0)
private theorem source364 : table11.word 364 = 0x105601992365b3 := by decide +kernel
private theorem verified364 : checkLocalExtensions 11 26 0x105601992365b3 targets364 witnesses364 = true := by
  decide +kernel
private theorem indices364 : checkTargetIndices table12 targets364 [] = true := by
  decide +kernel
private theorem accepts364 : LocalRowAccepted (table11.word 364) :=
  acceptLocalRow source364 verified364 indices364

private def targets365 : Array ℕ := #[]
private def witnesses365 : ℕ × ℕ := (0, 0x0)
private theorem source365 : table11.word 365 = 0x121601992365b3 := by decide +kernel
private theorem verified365 : checkLocalExtensions 11 26 0x121601992365b3 targets365 witnesses365 = true := by
  decide +kernel
private theorem indices365 : checkTargetIndices table12 targets365 [] = true := by
  decide +kernel
private theorem accepts365 : LocalRowAccepted (table11.word 365) :=
  acceptLocalRow source365 verified365 indices365

private def targets366 : Array ℕ := #[]
private def witnesses366 : ℕ × ℕ := (0, 0x0)
private theorem source366 : table11.word 366 = 0x141601992365b3 := by decide +kernel
private theorem verified366 : checkLocalExtensions 11 26 0x141601992365b3 targets366 witnesses366 = true := by
  decide +kernel
private theorem indices366 : checkTargetIndices table12 targets366 [] = true := by
  decide +kernel
private theorem accepts366 : LocalRowAccepted (table11.word 366) :=
  acceptLocalRow source366 verified366 indices366

private def targets367 : Array ℕ := #[]
private def witnesses367 : ℕ × ℕ := (0, 0x0)
private theorem source367 : table11.word 367 = 0x241601992365b3 := by decide +kernel
private theorem verified367 : checkLocalExtensions 11 26 0x241601992365b3 targets367 witnesses367 = true := by
  decide +kernel
private theorem indices367 : checkTargetIndices table12 targets367 [] = true := by
  decide +kernel
private theorem accepts367 : LocalRowAccepted (table11.word 367) :=
  acceptLocalRow source367 verified367 indices367

private def targets368 : Array ℕ := #[0x1386c08619e0499b3, 0x2430338970e0499b3, 0xb02c0191992365b3, 0xb02c0261992365b3, 0xb02c0491992365b3, 0xb02c0511992365b3, 0xb02c0861992365b3, 0xb02c0a21992365b3, 0xb02c1221992365b3, 0xb02c1601992365b3, 0xd02c1601992365b3, 0x1032c1601992365b3, 0x104ac1601992365b3, 0x108ac1601992365b3, 0x1412c1601992365b3, 0x1482c1601992365b3, 0x300ac1601992365b3, 0x3012c1601992365b3, 0x3082c1601992365b3, 0x3402c1601992365b3]
private def witnesses368 : ℕ × ℕ := (38, 0x273b1604a85900000690000014ab6972830500010684000024ab69718305000106820000ba9876543210001306800000ba9876543210001206100000ba9876540213001006080000ba9876543120001106040000ba9876543210001106020000ba9876543210001006010000b9a876543210000f04900000b9a876543120000e04840000b9a876543210000e04820000b9a876540213000d04180000b9a876543210000d04110000b9a876543210000c04090000b9a876543210000b04060000ba9876543210000f02900000ba9876543120000e02840000ba9876543210000e02820000ba9876540213000d02180000ba9876543210000d02110000ba9876543210000c02090000ba9876543210000b02060000ba9876543210000a01a00000a9b576843120000701840000a9b576843210000701820000ba9876543210000901600000a9b876543120000801240000a9b876543210000801220000a9b576843210000301060000a9b876543120000700a40000a9b876543210000700a20000a9b876543210000600860000a9b876540213000500580000a9b876543210000500510000a9b876543210000400490000a9b876543210000300260000a9b87654321000020019)
private theorem source368 : table11.word 368 = 0x2c1601992365b3 := by decide +kernel
private theorem verified368 : checkLocalExtensions 11 26 0x2c1601992365b3 targets368 witnesses368 = true := by
  decide +kernel
private theorem indices368 : checkTargetIndices table12 targets368 [59, 81, 242, 341, 442, 543, 624, 688, 774, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872] = true := by
  decide +kernel
private theorem accepts368 : LocalRowAccepted (table11.word 368) :=
  acceptLocalRow source368 verified368 indices368

private def targets369 : Array ℕ := #[0x114ec08619e0499b3, 0xd02c0191992365b3, 0x3c0092261992365b3, 0xd02c0261992365b3, 0x203340261992365b3, 0xd02c0491992365b3, 0x203340491992365b3, 0x39010c511992365b3, 0xd02c0511992365b3, 0x203340511992365b3, 0xd02c0861992365b3, 0x203340861992365b3, 0xd02c0a21992365b3, 0xd02c1601992365b3, 0x103341601992365b3, 0x104b41601992365b3, 0x108b41601992365b3, 0x141341601992365b3, 0x148341601992365b3, 0x203341601992365b3, 0x220b41601992365b3, 0x228341601992365b3, 0x300b41601992365b3, 0x301341601992365b3, 0x308341601992365b3]
private def witnesses369 : ℕ × ℕ := (38, 0x6972ba1048530007061800006972ba134850000706110000ba9876543210001806100000629714ba3850000206090000ba98765402130016060800004986ab572301000006060000ba9876543120001706040000ba9876543210001706020000ba9876543210001606010000ba9876543210001504500000ba9876540213001404480000ba987654321000140441000096b27a14085300090418000096b27a14385000090411000096b27a143850000604090000ba9876543210001304060000ba9876543210001202900000ba9876543120001102840000ba9876543210001102820000ba9876540213001002180000ba9876543210001002110000ba9876543210000f02090000ba9876543210000e0206000096b27a143850000b01a00000a9b576843120000c01840000a9b576843210000c01820000ab9876543210000d0160000096b17a24385000040124000096b27a143850000401220000a9b576843210000301060000a9b876543120000c00a40000a9b876543210000c00a20000a9b876543210000a00860000a9b876540213000800580000a9b876543210000800510000a9b876543210000500490000a9b876543210000300260000a9b87654321000010019)
private theorem source369 : table11.word 369 = 0x341601992365b3 := by decide +kernel
private theorem verified369 : checkLocalExtensions 11 26 0x341601992365b3 targets369 witnesses369 = true := by
  decide +kernel
private theorem indices369 : checkTargetIndices table12 targets369 [57, 243, 285, 343, 382, 443, 455, 502, 544, 557, 625, 639, 691, 863, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883] = true := by
  decide +kernel
private theorem accepts369 : LocalRowAccepted (table11.word 369) :=
  acceptLocalRow source369 verified369 indices369

private def targets370 : Array ℕ := #[]
private def witnesses370 : ℕ × ℕ := (0, 0x0)
private theorem source370 : table11.word 370 = 0x403601992365b3 := by decide +kernel
private theorem verified370 : checkLocalExtensions 11 26 0x403601992365b3 targets370 witnesses370 = true := by
  decide +kernel
private theorem indices370 : checkTargetIndices table12 targets370 [] = true := by
  decide +kernel
private theorem accepts370 : LocalRowAccepted (table11.word 370) :=
  acceptLocalRow source370 verified370 indices370

private def targets371 : Array ℕ := #[]
private def witnesses371 : ℕ × ℕ := (0, 0x0)
private theorem source371 : table11.word 371 = 0x405601992365b3 := by decide +kernel
private theorem verified371 : checkLocalExtensions 11 26 0x405601992365b3 targets371 witnesses371 = true := by
  decide +kernel
private theorem indices371 : checkTargetIndices table12 targets371 [] = true := by
  decide +kernel
private theorem accepts371 : LocalRowAccepted (table11.word 371) :=
  acceptLocalRow source371 verified371 indices371

theorem localBlock30 (i : ℕ) (hi : 360 ≤ i ∧ i < 372) :
    LocalRowAccepted (table11.word i) := by
  by_cases h360 : i = 360
  · rw [h360]; exact accepts360
  by_cases h361 : i = 361
  · rw [h361]; exact accepts361
  by_cases h362 : i = 362
  · rw [h362]; exact accepts362
  by_cases h363 : i = 363
  · rw [h363]; exact accepts363
  by_cases h364 : i = 364
  · rw [h364]; exact accepts364
  by_cases h365 : i = 365
  · rw [h365]; exact accepts365
  by_cases h366 : i = 366
  · rw [h366]; exact accepts366
  by_cases h367 : i = 367
  · rw [h367]; exact accepts367
  by_cases h368 : i = 368
  · rw [h368]; exact accepts368
  by_cases h369 : i = 369
  · rw [h369]; exact accepts369
  by_cases h370 : i = 370
  · rw [h370]; exact accepts370
  rw [show i = 371 by omega]; exact accepts371
end Erdos23Residual25D12
