import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets468 : Array ℕ := #[]
private def witnesses468 : ℕ × ℕ := (0, 0x0)
private theorem source468 : table11.word 468 = 0x1226e00cce5b3 := by decide +kernel
private theorem verified468 : checkLocalExtensions 11 26 0x1226e00cce5b3 targets468 witnesses468 = true := by
  decide +kernel
private theorem indices468 : checkTargetIndices table12 targets468 [] = true := by
  decide +kernel
private theorem accepts468 : LocalRowAccepted (table11.word 468) :=
  acceptLocalRow source468 verified468 indices468

private def targets469 : Array ℕ := #[]
private def witnesses469 : ℕ × ℕ := (0, 0x0)
private theorem source469 : table11.word 469 = 0x4426e00cce5b3 := by decide +kernel
private theorem verified469 : checkLocalExtensions 11 26 0x4426e00cce5b3 targets469 witnesses469 = true := by
  decide +kernel
private theorem indices469 : checkTargetIndices table12 targets469 [] = true := by
  decide +kernel
private theorem accepts469 : LocalRowAccepted (table11.word 469) :=
  acceptLocalRow source469 verified469 indices469

private def targets470 : Array ℕ := #[0x24804c191992365b3, 0x248244191992365b3, 0x248640191992365b3, 0xb0245221992365b3, 0x1304c19e00cce5b3, 0x1304c26e00cce5b3, 0x2304c26e00cce5b3, 0x3104c26e00cce5b3, 0x7004c26e00cce5b3, 0x8304c26e00cce5b3, 0x10484c26e00cce5b3, 0x16004c26e00cce5b3, 0x18084c26e00cce5b3, 0x30084c26e00cce5b3, 0x32004c26e00cce5b3, 0x38004c26e00cce5b3]
private def witnesses470 : ℕ × ℕ := (39, 0xba9876543210000f0700000086437b052a91000206800000ba9876543210000e06400000ba9876530214000d06100000ba9876540213000d06080000ba9876543210000d06010000b9a876530214000c05100000b9a876540213000c05080000b9a876543210000c05010000b9a876543210000b04c0000086937b052a4100010490000086947b052a3100010488000086947b352a01000104810000b9a876504213000a04180000b9a876534210000a04110000b9a876543210000a04090000ba9876530214000c03100000ba9876540213000c03080000ba9876543210000c03010000ba9876543210000b02c0000086a37b05294100010290000086a47b05293100010288000086a47b352901000102810000ba9876504213000a02180000ba9876534210000a02110000ba9876543210000a020900007a92b81046530003011800007a92b81346500003011100007a92b8143650000301090000ba9876543210000901060000ba9876543210000800e0000086a97b05243100000098000086a97b35240100000091000086a97b452301000000890000ba9876543120000700640000ba9876543210000700620000ba9876543210000600460000ba9876543210000500260000a9b87654321000040019)
private theorem source470 : table11.word 470 = 0x4c26e00cce5b3 := by decide +kernel
private theorem verified470 : checkLocalExtensions 11 26 0x4c26e00cce5b3 targets470 witnesses470 = true := by
  decide +kernel
private theorem indices470 : checkTargetIndices table12 targets470 [179, 238, 264, 751, 1169, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228] = true := by
  decide +kernel
private theorem accepts470 : LocalRowAccepted (table11.word 470) :=
  acceptLocalRow source470 verified470 indices470

private def targets471 : Array ℕ := #[]
private def witnesses471 : ℕ × ℕ := (0, 0x0)
private theorem source471 : table11.word 471 = 0x8426e00cce5b3 := by decide +kernel
private theorem verified471 : checkLocalExtensions 11 26 0x8426e00cce5b3 targets471 witnesses471 = true := by
  decide +kernel
private theorem indices471 : checkTargetIndices table12 targets471 [] = true := by
  decide +kernel
private theorem accepts471 : LocalRowAccepted (table11.word 471) :=
  acceptLocalRow source471 verified471 indices471

private def targets472 : Array ℕ := #[0xb020c261992365b3, 0xb0249221992365b3, 0x148413221992365b3, 0x2304c19e00cce5b3, 0x2304c26e00cce5b3, 0x3108c26e00cce5b3, 0x7008c26e00cce5b3, 0x8308c26e00cce5b3, 0x10488c26e00cce5b3, 0x16008c26e00cce5b3, 0x18088c26e00cce5b3, 0x30088c26e00cce5b3, 0x34008c26e00cce5b3, 0x38008c26e00cce5b3]
private def witnesses472 : ℕ × ℕ := (38, 0xba9876543210000d07000000ba9876543210000c06800000ba9876530214000b06100000ba9876540213000b06080000ba9876543210000b06010000b9a875630214000a05100000b9a875640213000a05080000b9a875643210000a05010000b9a875643210000904a0000089537b062a4100020490000089547b062a3100020488000089547b362a01000204810000b9a875604213000804180000b9a875634210000804110000b9a875643210000804090000ba9876530214000a03100000ba9876540213000a03080000ba9876543210000a03010000ba9876543210000902c000008a637b0529410002029000008a647b0529310002028800008a647b352901000202810000ba9876504213000802180000ba9876534210000802110000ba98765432100008020900007a92b81046530001011800007a92b81346500001011100007a92b8143650000101090000ba9876543210000701060000ba9876543210000600e000008a96b75042130000009800008a96b75342100000009100008a96b7543210000000890000ba9876543120000500640000ba98765432100005006200009ba875643210000400460000ab9876543210000400260000a9b87654321000030019)
private theorem source472 : table11.word 472 = 0x8c26e00cce5b3 := by decide +kernel
private theorem verified472 : checkLocalExtensions 11 26 0x8c26e00cce5b3 targets472 witnesses472 = true := by
  decide +kernel
private theorem indices472 : checkTargetIndices table12 targets472 [306, 763, 795, 1170, 1219, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237] = true := by
  decide +kernel
private theorem accepts472 : LocalRowAccepted (table11.word 472) :=
  acceptLocalRow source472 verified472 indices472

private def targets473 : Array ℕ := #[]
private def witnesses473 : ℕ × ℕ := (0, 0x0)
private theorem source473 : table11.word 473 = 0xc026e00cce5b3 := by decide +kernel
private theorem verified473 : checkLocalExtensions 11 26 0xc026e00cce5b3 targets473 witnesses473 = true := by
  decide +kernel
private theorem indices473 : checkTargetIndices table12 targets473 [] = true := by
  decide +kernel
private theorem accepts473 : LocalRowAccepted (table11.word 473) :=
  acceptLocalRow source473 verified473 indices473

private def targets474 : Array ℕ := #[0xb0244261992365b3, 0x148423221992365b3, 0x3104c19e00cce5b3, 0x3104c26e00cce5b3, 0x3108c26e00cce5b3, 0x700c426e00cce5b3, 0x1048c426e00cce5b3, 0x1600c426e00cce5b3, 0x1808c426e00cce5b3, 0x3008c426e00cce5b3, 0x3400c426e00cce5b3]
private def witnesses474 : ℕ × ℕ := (38, 0xb9a782143650000a07000000ba9876543210000a06800000ba9876530214000906100000ba9876540213000906080000ba987654321000090601000079238b016a4500010510000079248b016a35000105080000b9a78214365000070504000079248b316a05000105010000b9a782130654000804900000b9a782140653000804880000b9a782143650000804810000b9a782104653000604180000b9a782134650000604110000b9a782143650000604090000ba9876530214000803100000ba9876540213000803080000ba9876543210000803010000ba9876543210000702c000008a637b0529410001029000008a647b0529310001028800008a647b352901000102810000ba9876504213000602180000ba9876534210000602110000ba987654321000060209000079a2b810465300000118000079a2b813465000000111000079a2b8143650000001090000b9a782143650000501060000ba9876543210000500e000008a96b75042130000009800008a96b75342100000009100008a96b75432100000008900009ba7821436500004006400009ba782143650000300620000ab9876543210000400460000ab9876543210000300260000a9b87654321000020019)
private theorem source474 : table11.word 474 = 0xc426e00cce5b3 := by decide +kernel
private theorem verified474 : checkLocalExtensions 11 26 0xc426e00cce5b3 targets474 witnesses474 = true := by
  decide +kernel
private theorem indices474 : checkTargetIndices table12 targets474 [321, 812, 1171, 1220, 1229, 1238, 1239, 1240, 1241, 1242, 1243] = true := by
  decide +kernel
private theorem accepts474 : LocalRowAccepted (table11.word 474) :=
  acceptLocalRow source474 verified474 indices474

private def targets475 : Array ℕ := #[]
private def witnesses475 : ℕ × ℕ := (0, 0x0)
private theorem source475 : table11.word 475 = 0x10226e00cce5b3 := by decide +kernel
private theorem verified475 : checkLocalExtensions 11 26 0x10226e00cce5b3 targets475 witnesses475 = true := by
  decide +kernel
private theorem indices475 : checkTargetIndices table12 targets475 [] = true := by
  decide +kernel
private theorem accepts475 : LocalRowAccepted (table11.word 475) :=
  acceptLocalRow source475 verified475 indices475

private def targets476 : Array ℕ := #[]
private def witnesses476 : ℕ × ℕ := (0, 0x0)
private theorem source476 : table11.word 476 = 0x14026e00cce5b3 := by decide +kernel
private theorem verified476 : checkLocalExtensions 11 26 0x14026e00cce5b3 targets476 witnesses476 = true := by
  decide +kernel
private theorem indices476 : checkTargetIndices table12 targets476 [] = true := by
  decide +kernel
private theorem accepts476 : LocalRowAccepted (table11.word 476) :=
  acceptLocalRow source476 verified476 indices476

private def targets477 : Array ℕ := #[]
private def witnesses477 : ℕ × ℕ := (0, 0x0)
private theorem source477 : table11.word 477 = 0x18026e00cce5b3 := by decide +kernel
private theorem verified477 : checkLocalExtensions 11 26 0x18026e00cce5b3 targets477 witnesses477 = true := by
  decide +kernel
private theorem indices477 : checkTargetIndices table12 targets477 [] = true := by
  decide +kernel
private theorem accepts477 : LocalRowAccepted (table11.word 477) :=
  acceptLocalRow source477 verified477 indices477

private def targets478 : Array ℕ := #[0x1cf047019e0499b3, 0xb02c0261992365b3, 0x2032c1221992365b3, 0x148521221992365b3, 0x7004c19e00cce5b3, 0x7004c26e00cce5b3, 0x7008c26e00cce5b3, 0x700c426e00cce5b3, 0x701c026e00cce5b3, 0x831c026e00cce5b3, 0x1049c026e00cce5b3, 0x1601c026e00cce5b3, 0x1809c026e00cce5b3, 0x2809c026e00cce5b3, 0x2811c026e00cce5b3, 0x3801c026e00cce5b3]
private def witnesses478 : ℕ × ℕ := (39, 0x3ba9876520410000071000004ba9876520310000070800004ba987652301000007010000ba9876543210000f07000000b89a76530214000c06100000b89a76540213000c06080000b89a76543210000c06010000ba9876530214000d05100000ba9876540213000d05080000ba9876543120000e05040000ba9876543210000e05020000ba9876543210000d050100008792ba1046530002041800008792ba1346500002041100008792ba143650000204090000b89a76543210000904060000ba9876530214000c03100000ba9876540213000c03080000ba9876543210000c03010000ba9876543210000b02c00000a8637b052941000302900000a8647b052931000302880000a8647b352901000302810000ba9876504213000a02180000ba9876534210000a02110000ba9876543210000a02090000a792b8104653000201180000a792b8134650000201110000a792b8143650000201090000ba9876543210000901060000ba9876543210000800e00000a896b7504213000100980000a896b7534210000100910000a896b7543210000100890000ab9876543120000700640000ab9876543210000700620000ab9876543210000600460000ab9876543210000500260000a9b87654321000040019)
private theorem source478 : table11.word 478 = 0x1c026e00cce5b3 := by decide +kernel
private theorem verified478 : checkLocalExtensions 11 26 0x1c026e00cce5b3 targets478 witnesses478 = true := by
  decide +kernel
private theorem indices478 : checkTargetIndices table12 targets478 [33, 341, 781, 856, 1172, 1221, 1230, 1238, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251] = true := by
  decide +kernel
private theorem accepts478 : LocalRowAccepted (table11.word 478) :=
  acceptLocalRow source478 verified478 indices478

private def targets479 : Array ℕ := #[]
private def witnesses479 : ℕ × ℕ := (0, 0x0)
private theorem source479 : table11.word 479 = 0x20226e00cce5b3 := by decide +kernel
private theorem verified479 : checkLocalExtensions 11 26 0x20226e00cce5b3 targets479 witnesses479 = true := by
  decide +kernel
private theorem indices479 : checkTargetIndices table12 targets479 [] = true := by
  decide +kernel
private theorem accepts479 : LocalRowAccepted (table11.word 479) :=
  acceptLocalRow source479 verified479 indices479

theorem localBlock39 (i : ℕ) (hi : 468 ≤ i ∧ i < 480) :
    LocalRowAccepted (table11.word i) := by
  by_cases h468 : i = 468
  · rw [h468]; exact accepts468
  by_cases h469 : i = 469
  · rw [h469]; exact accepts469
  by_cases h470 : i = 470
  · rw [h470]; exact accepts470
  by_cases h471 : i = 471
  · rw [h471]; exact accepts471
  by_cases h472 : i = 472
  · rw [h472]; exact accepts472
  by_cases h473 : i = 473
  · rw [h473]; exact accepts473
  by_cases h474 : i = 474
  · rw [h474]; exact accepts474
  by_cases h475 : i = 475
  · rw [h475]; exact accepts475
  by_cases h476 : i = 476
  · rw [h476]; exact accepts476
  by_cases h477 : i = 477
  · rw [h477]; exact accepts477
  by_cases h478 : i = 478
  · rw [h478]; exact accepts478
  rw [show i = 479 by omega]; exact accepts479
end Erdos23Residual25D12
