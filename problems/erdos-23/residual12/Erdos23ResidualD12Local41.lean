import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets480 : Array ℕ := #[]
private def witnesses480 : ℕ × ℕ := (0, 0x0)
private theorem source480 : table11.word 480 = 0x20426e00cce5b3 := by decide +kernel
private theorem verified480 : checkLocalExtensions 11 26 0x20426e00cce5b3 targets480 witnesses480 = true := by
  decide +kernel
private theorem indices480 : checkTargetIndices table12 targets480 [] = true := by
  decide +kernel
private theorem accepts480 : LocalRowAccepted (table11.word 480) :=
  acceptLocalRow source480 verified480 indices480

private def targets481 : Array ℕ := #[0xa36c08619e0499b3, 0x2032c0261992365b3, 0x348244491992365b3, 0xb02c1221992365b3, 0x204d21221992365b3, 0x8304c19e00cce5b3, 0x8304c26e00cce5b3, 0x8308c26e00cce5b3, 0x700c426e00cce5b3, 0x831c026e00cce5b3, 0x8320c26e00cce5b3, 0x104a0c26e00cce5b3, 0x16020c26e00cce5b3, 0x180a0c26e00cce5b3, 0x240a0c26e00cce5b3, 0x25020c26e00cce5b3, 0x26020c26e00cce5b3, 0x34020c26e00cce5b3]
private def witnesses481 : ℕ × ℕ := (41, 0x48a5b6793210000006c0000086a37b05294100020690000086a47b05293100020688000086a47b352901000206810000ba9876543210001106800000b798a6543210000c064000007863ab0529410004061000007864ab0529310004060800007864ab352901000406010000ba9876543210001004c00000ba9876543210000f04a00000ba9876530214000e04900000ba9876540213000e04880000ba9876543210000e048100007b98a65432100009046000007896ba5042130001041800007896ba5342100001041100007896ba543210000104090000ba9876530214000d03100000ba9876540213000d03080000ba9876543210000d03010000ba9876543210000c02c00000a8637b052941000402900000a8647b052931000402880000a8647b352901000402810000ba9876504213000b02180000ba9876534210000b02110000ba9876543210000b02090000a792b8104653000301180000a792b8134650000301110000a792b8143650000301090000ba9876543210000a01060000ab9876543210000900e00000a896b7504213000100980000a896b7534210000100910000a896b7543210000100890000a9b781243650000800640000a9b782143650000800620000ab9876543210000700460000ab9876543210000600260000a9b87654321000050019)
private theorem source481 : table11.word 481 = 0x20c26e00cce5b3 := by decide +kernel
private theorem verified481 : checkLocalExtensions 11 26 0x20c26e00cce5b3 targets481 witnesses481 = true := by
  decide +kernel
private theorem indices481 : checkTargetIndices table12 targets481 [53, 350, 441, 774, 858, 1173, 1222, 1231, 1238, 1245, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259] = true := by
  decide +kernel
private theorem accepts481 : LocalRowAccepted (table11.word 481) :=
  acceptLocalRow source481 verified481 indices481

private def targets482 : Array ℕ := #[]
private def witnesses482 : ℕ × ℕ := (0, 0x0)
private theorem source482 : table11.word 482 = 0x40226e00cce5b3 := by decide +kernel
private theorem verified482 : checkLocalExtensions 11 26 0x40226e00cce5b3 targets482 witnesses482 = true := by
  decide +kernel
private theorem indices482 : checkTargetIndices table12 targets482 [] = true := by
  decide +kernel
private theorem accepts482 : LocalRowAccepted (table11.word 482) :=
  acceptLocalRow source482 verified482 indices482

private def targets483 : Array ℕ := #[0x14820c261992365b3, 0x148244261992365b3, 0x248244261992365b3, 0x148249221992365b3, 0x104ac1221992365b3, 0x108ac1221992365b3, 0x20484c19e00cce5b3, 0x10484c26e00cce5b3, 0x10488c26e00cce5b3, 0x1048c426e00cce5b3, 0x1049c026e00cce5b3, 0x104a0c26e00cce5b3, 0x104c1226e00cce5b3, 0x108c1226e00cce5b3, 0x16041226e00cce5b3, 0x180c1226e00cce5b3, 0x18841226e00cce5b3, 0x20341226e00cce5b3, 0x21141226e00cce5b3, 0x22141226e00cce5b3, 0x23041226e00cce5b3, 0x24841226e00cce5b3, 0x25041226e00cce5b3, 0x26041226e00cce5b3, 0x28141226e00cce5b3, 0x28841226e00cce5b3]
private def witnesses483 : ℕ × ℕ := (35, 0xba9876543210001905100000ba9876543120001805040000ba9876543210001805020000ba9876543210001704c00000ba9876543210001604a00000ba9876543210001504900000ba9876543210001404600000ba9876543120001304440000ba9876543210001304420000ba9876543120001204240000ba9876543210001204220000ba9876543210001104060000ba9876543210001003100000ba9876540213000f03080000ba9876543210000f03010000ba9876543210000e02c000008a637b05294100030290000086a47b05293100020288000086a47b352901000202810000ba9876540213000d02180000ba9876543210000d02110000ba9876543210000c02090000a792b8104653000501180000a792b8134650000501110000a792b8143650000401090000ab9876543210000b01060000ab9876543210000a00e000008a697b0524310001009800008a697b3524010001009100008a697b452301000000890000ab9876543120000900640000ab9876543210000900620000ab9876543210000800460000ab9876543210000700260000a9b87654321000060019)
private theorem source483 : table11.word 483 = 0x41226e00cce5b3 := by decide +kernel
private theorem verified483 : checkLocalExtensions 11 26 0x41226e00cce5b3 targets483 witnesses483 = true := by
  decide +kernel
private theorem indices483 : checkTargetIndices table12 targets483 [312, 328, 336, 769, 775, 776, 1181, 1223, 1232, 1239, 1246, 1253, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272, 1273] = true := by
  decide +kernel
private theorem accepts483 : LocalRowAccepted (table11.word 483) :=
  acceptLocalRow source483 verified483 indices483

private def targets484 : Array ℕ := #[]
private def witnesses484 : ℕ × ℕ := (0, 0x0)
private theorem source484 : table11.word 484 = 0x48026e00cce5b3 := by decide +kernel
private theorem verified484 : checkLocalExtensions 11 26 0x48026e00cce5b3 targets484 witnesses484 = true := by
  decide +kernel
private theorem indices484 : checkTargetIndices table12 targets484 [] = true := by
  decide +kernel
private theorem accepts484 : LocalRowAccepted (table11.word 484) :=
  acceptLocalRow source484 verified484 indices484

private def targets485 : Array ℕ := #[]
private def witnesses485 : ℕ × ℕ := (0, 0x0)
private theorem source485 : table11.word 485 = 0x50026e00cce5b3 := by decide +kernel
private theorem verified485 : checkLocalExtensions 11 26 0x50026e00cce5b3 targets485 witnesses485 = true := by
  decide +kernel
private theorem indices485 : checkTargetIndices table12 targets485 [] = true := by
  decide +kernel
private theorem accepts485 : LocalRowAccepted (table11.word 485) :=
  acceptLocalRow source485 verified485 indices485

private def targets486 : Array ℕ := #[0x1cec08619e0499b3, 0xa36c08619e0499b3, 0x1a02c0261992365b3, 0x3022c1221992365b3, 0x148509221992365b3, 0x26004c19e00cce5b3, 0x16004c26e00cce5b3, 0x16008c26e00cce5b3, 0x1600c426e00cce5b3, 0x1601c026e00cce5b3, 0x16020c26e00cce5b3, 0x16041226e00cce5b3, 0x16058026e00cce5b3, 0x180d8026e00cce5b3, 0x20358026e00cce5b3, 0x204d8026e00cce5b3, 0x21158026e00cce5b3, 0x280d8026e00cce5b3, 0x28158026e00cce5b3]
private def witnesses486 : ℕ × ℕ := (38, 0xab9876524310000051800003ab987652401000005110000ba98765302140011051000004ab987652301000005090000ba987654021300110508000048b5a6793210000105060000ba9876543120001205040000ba9876543210001205020000ba9876543210001105010000ba9876543120001004240000ba9876543210001004220000ba9876504213000f04180000ba9876534210000f04110000ba9876543210000f04090000ba9876543210000e04060000ba9876530214000d03100000ba9876540213000d03080000ba9876543210000d03010000ba9876543210000c02c000008a637b0529410004029000008a647b0529310004028800008a647b352901000402810000ab9876504213000b02180000ab9876534210000b02110000ab9876543210000b02090000a792b8104653000301180000a792b8134650000301110000a792b8143650000301090000ab9876543210000a01060000ab9876543210000900e00000a896b7504213000200980000a896b7534210000200910000a896b7543210000200890000ab9876543120000800640000ab9876543210000800620000ab9876543210000700460000ab9876543210000600260000a9b87654321000050019)
private theorem source486 : table11.word 486 = 0x58026e00cce5b3 := by decide +kernel
private theorem verified486 : checkLocalExtensions 11 26 0x58026e00cce5b3 targets486 witnesses486 = true := by
  decide +kernel
private theorem indices486 : checkTargetIndices table12 targets486 [47, 53, 348, 786, 848, 1182, 1224, 1233, 1240, 1247, 1254, 1262, 1274, 1275, 1276, 1277, 1278, 1279, 1280] = true := by
  decide +kernel
private theorem accepts486 : LocalRowAccepted (table11.word 486) :=
  acceptLocalRow source486 verified486 indices486

private def targets487 : Array ℕ := #[]
private def witnesses487 : ℕ × ℕ := (0, 0x0)
private theorem source487 : table11.word 487 = 0x60026e00cce5b3 := by decide +kernel
private theorem verified487 : checkLocalExtensions 11 26 0x60026e00cce5b3 targets487 witnesses487 = true := by
  decide +kernel
private theorem indices487 : checkTargetIndices table12 targets487 [] = true := by
  decide +kernel
private theorem accepts487 : LocalRowAccepted (table11.word 487) :=
  acceptLocalRow source487 verified487 indices487

private def targets488 : Array ℕ := #[0x1cf047019e0499b3, 0x300ac0261992365b3, 0x3082c0261992365b3, 0x3482c0261992365b3, 0x120ac1221992365b3, 0x1282c1221992365b3, 0x20c483221992365b3, 0x204ca1221992365b3, 0x20c60226e00cce5b3, 0x203521221992365b3, 0x212521221992365b3, 0x28084c19e00cce5b3, 0x18084c26e00cce5b3, 0x18088c26e00cce5b3, 0x1808c426e00cce5b3, 0x1809c026e00cce5b3, 0x180a0c26e00cce5b3, 0x180c1226e00cce5b3, 0x18841226e00cce5b3, 0x180d8026e00cce5b3, 0x180e0226e00cce5b3, 0x18460226e00cce5b3, 0x22160226e00cce5b3, 0x23060226e00cce5b3, 0x24460226e00cce5b3, 0x25060226e00cce5b3, 0x26060226e00cce5b3]
private def witnesses488 : ℕ × ℕ := (36, 0x4ab987652301000004e00000ba9876543210001a04c00000ba9876543210001904a00000a896b7504213000304980000ba9876534210001804900000ba9876543210001804880000ba9876543210001704600000ba9876543120001604440000ba98765432100016044200007864ba3129050006042400007864ba321905000604220000ba98765432100008041800007864ba352901000704060000ba9876534210001503100000ba9876543210001503080000ba9876543210001403010000ab9876543210001302c00000a8637b052941000a02900000a8647b052931000a02880000a8647b352901000902810000ab9876504213001202180000ab9876534210001102110000ab9876543210001102090000a792b8104653000501180000a792b8134650000401110000a792b8143650000401090000ab9876543210001001060000ab9876543210000f00e00000a896b7504213000200980000a896b7534210000100910000a896b7543210000100890000ab9876543120000e00640000ab9876543210000e00620000ab9876543210000d00460000ab9876543210000c00260000a9b876543210000b0019)
private theorem source488 : table11.word 488 = 0x60226e00cce5b3 := by decide +kernel
private theorem verified488 : checkLocalExtensions 11 26 0x60226e00cce5b3 targets488 witnesses488 = true := by
  decide +kernel
private theorem indices488 : checkTargetIndices table12 targets488 [33, 355, 356, 358, 777, 778, 828, 840, 846, 857, 859, 1183, 1225, 1234, 1241, 1248, 1255, 1263, 1264, 1275, 1281, 1282, 1283, 1284, 1285, 1286, 1287] = true := by
  decide +kernel
private theorem accepts488 : LocalRowAccepted (table11.word 488) :=
  acceptLocalRow source488 verified488 indices488

private def targets489 : Array ℕ := #[]
private def witnesses489 : ℕ × ℕ := (0, 0x0)
private theorem source489 : table11.word 489 = 0x60481e00cce5b3 := by decide +kernel
private theorem verified489 : checkLocalExtensions 11 26 0x60481e00cce5b3 targets489 witnesses489 = true := by
  decide +kernel
private theorem indices489 : checkTargetIndices table12 targets489 [] = true := by
  decide +kernel
private theorem accepts489 : LocalRowAccepted (table11.word 489) :=
  acceptLocalRow source489 verified489 indices489

private def targets490 : Array ℕ := #[]
private def witnesses490 : ℕ × ℕ := (0, 0x0)
private theorem source490 : table11.word 490 = 0x61081e00cce5b3 := by decide +kernel
private theorem verified490 : checkLocalExtensions 11 26 0x61081e00cce5b3 targets490 witnesses490 = true := by
  decide +kernel
private theorem indices490 : checkTargetIndices table12 targets490 [] = true := by
  decide +kernel
private theorem accepts490 : LocalRowAccepted (table11.word 490) :=
  acceptLocalRow source490 verified490 indices490

private def targets491 : Array ℕ := #[]
private def witnesses491 : ℕ × ℕ := (0, 0x0)
private theorem source491 : table11.word 491 = 0x604a0e00cce5b3 := by decide +kernel
private theorem verified491 : checkLocalExtensions 11 26 0x604a0e00cce5b3 targets491 witnesses491 = true := by
  decide +kernel
private theorem indices491 : checkTargetIndices table12 targets491 [] = true := by
  decide +kernel
private theorem accepts491 : LocalRowAccepted (table11.word 491) :=
  acceptLocalRow source491 verified491 indices491

theorem localBlock40 (i : ℕ) (hi : 480 ≤ i ∧ i < 492) :
    LocalRowAccepted (table11.word i) := by
  by_cases h480 : i = 480
  · rw [h480]; exact accepts480
  by_cases h481 : i = 481
  · rw [h481]; exact accepts481
  by_cases h482 : i = 482
  · rw [h482]; exact accepts482
  by_cases h483 : i = 483
  · rw [h483]; exact accepts483
  by_cases h484 : i = 484
  · rw [h484]; exact accepts484
  by_cases h485 : i = 485
  · rw [h485]; exact accepts485
  by_cases h486 : i = 486
  · rw [h486]; exact accepts486
  by_cases h487 : i = 487
  · rw [h487]; exact accepts487
  by_cases h488 : i = 488
  · rw [h488]; exact accepts488
  by_cases h489 : i = 489
  · rw [h489]; exact accepts489
  by_cases h490 : i = 490
  · rw [h490]; exact accepts490
  rw [show i = 491 by omega]; exact accepts491
end Erdos23Residual25D12
