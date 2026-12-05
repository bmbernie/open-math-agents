import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets696 : Array ℕ := #[0x1c020c261992365b3, 0x1c0244261992365b3, 0x242244261992365b3, 0x142249221992365b3, 0x16041226e00cce5b3, 0x24841226e00cce5b3, 0x84e80062632ce5b3, 0x23680092632ce5b3, 0x30800d092632ce5b3, 0x4488dc0064cce5b3, 0x10488dc0064cce5b3, 0x448c5c0064cce5b3, 0x1048c5c0064cce5b3, 0x48913c0064cce5b3, 0xe0113c0064cce5b3, 0x103113c0064cce5b3, 0x111113c0064cce5b3, 0x203113c0064cce5b3, 0x211113c0064cce5b3, 0x221113c0064cce5b3, 0x230113c0064cce5b3, 0x288113c0064cce5b3, 0x2a0113c0064cce5b3, 0x301113c0064cce5b3, 0x308113c0064cce5b3, 0x310113c0064cce5b3]
private def witnesses696 : ℕ × ℕ := (35, 0xba9876543210001906200000ba9876543210001806100000ba9876543120001706040000ba9876543210001706020000ba9876543210001605400000964b8a573210000505200000ba9876543210001505100000ba9876543210001404600000ba9876543120001304440000ba9876543210001304420000ba9876543120001204240000ba9876543210001204220000ba9876543210001104060000ba9876543120001002240000ba98765432100010022200008a9b67052431000c021800008a9b67352401000c021100008a9b67452301000a02090000ba9876543210000f02060000ba9876543210000e01c000009a638b05274100030190000096a48b05273100020188000096a48b3527010002018100009a7b865432100004016000009a678b0524310001011800009a678b3524010001011100009a678b452301000001090000ba9876540213000d00980000ba9876543210000d009100009864ba573210000800890000ab9876543120000b00640000ab9876543210000b00620000ab9876543210000900460000a986b7452301000700260000a987b654321000060019)
private theorem source696 : table11.word 696 = 0x113c0064cce5b3 := by decide +kernel
private theorem verified696 : checkLocalExtensions 11 26 0x113c0064cce5b3 targets696 witnesses696 = true := by
  decide +kernel
private theorem indices696 : checkTargetIndices table12 targets696 [314, 330, 335, 768, 1262, 1269, 1459, 1468, 1935, 2167, 2170, 2179, 2182, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202] = true := by
  decide +kernel
private theorem accepts696 : LocalRowAccepted (table11.word 696) :=
  acceptLocalRow source696 verified696 indices696

private def targets697 : Array ℕ := #[]
private def witnesses697 : ℕ × ℕ := (0, 0x0)
private theorem source697 : table11.word 697 = 0x181c0064cce5b3 := by decide +kernel
private theorem verified697 : checkLocalExtensions 11 26 0x181c0064cce5b3 targets697 witnesses697 = true := by
  decide +kernel
private theorem indices697 : checkTargetIndices table12 targets697 [] = true := by
  decide +kernel
private theorem accepts697 : LocalRowAccepted (table11.word 697) :=
  acceptLocalRow source697 verified697 indices697

private def targets698 : Array ℕ := #[]
private def witnesses698 : ℕ × ℕ := (0, 0x0)
private theorem source698 : table11.word 698 = 0x203c0064cce5b3 := by decide +kernel
private theorem verified698 : checkLocalExtensions 11 26 0x203c0064cce5b3 targets698 witnesses698 = true := by
  decide +kernel
private theorem indices698 : checkTargetIndices table12 targets698 [] = true := by
  decide +kernel
private theorem accepts698 : LocalRowAccepted (table11.word 698) :=
  acceptLocalRow source698 verified698 indices698

private def targets699 : Array ℕ := #[]
private def witnesses699 : ℕ × ℕ := (0, 0x0)
private theorem source699 : table11.word 699 = 0x241c0064cce5b3 := by decide +kernel
private theorem verified699 : checkLocalExtensions 11 26 0x241c0064cce5b3 targets699 witnesses699 = true := by
  decide +kernel
private theorem indices699 : checkTargetIndices table12 targets699 [] = true := by
  decide +kernel
private theorem accepts699 : LocalRowAccepted (table11.word 699) :=
  acceptLocalRow source699 verified699 indices699

private def targets700 : Array ℕ := #[]
private def witnesses700 : ℕ × ℕ := (0, 0x0)
private theorem source700 : table11.word 700 = 0x281c0064cce5b3 := by decide +kernel
private theorem verified700 : checkLocalExtensions 11 26 0x281c0064cce5b3 targets700 witnesses700 = true := by
  decide +kernel
private theorem indices700 : checkTargetIndices table12 targets700 [] = true := by
  decide +kernel
private theorem accepts700 : LocalRowAccepted (table11.word 700) :=
  acceptLocalRow source700 verified700 indices700

private def targets701 : Array ℕ := #[]
private def witnesses701 : ℕ × ℕ := (0, 0x0)
private theorem source701 : table11.word 701 = 0x301c0064cce5b3 := by decide +kernel
private theorem verified701 : checkLocalExtensions 11 26 0x301c0064cce5b3 targets701 witnesses701 = true := by
  decide +kernel
private theorem indices701 : checkTargetIndices table12 targets701 [] = true := by
  decide +kernel
private theorem accepts701 : LocalRowAccepted (table11.word 701) :=
  acceptLocalRow source701 verified701 indices701

private def targets702 : Array ℕ := #[0xa37047019e0499b3, 0x2230338970e0499b3, 0x1a0680261992365b3, 0x142509221992365b3, 0x16058026e00cce5b3, 0x3809c0e0e00cce5b3, 0x1a0680062632ce5b3, 0x1a0680092632ce5b3, 0xe008dc0064cce5b3, 0xe00c5c0064cce5b3, 0xe0113c0064cce5b3, 0xe0381c0064cce5b3, 0x103381c0064cce5b3, 0x104b81c0064cce5b3, 0x111381c0064cce5b3, 0x300b81c0064cce5b3, 0x301381c0064cce5b3, 0x310381c0064cce5b3]
private def witnesses702 : ℕ × ℕ := (40, 0x4ba5968731200000062400004ba596873210000006220000ba9876543210001106200000508a97b6243100010618000035ba96874210000106110000ba9876530214000f0610000045ba96873210000106090000ba9876540213000f060800005430621b8a97000506060000ba9876543120001006040000ba9876543210001006020000ba9876543210000f06010000b9a876543120000e04240000b9a876543210000e04220000b9a876504213000d04180000b9a876534210000d04110000b9a876543210000d04090000b9a876543210000c04060000ba9876543120000e02240000ba9876543210000e02220000ba9876504213000d02180000ba9876534210000d02110000ba9876543210000d02090000ba9876543210000c02060000ba9876543210000b01c00000a9638b052741000301900000a9648b052731000301880000a9648b352701000301810000a97b86543210000401600000a976b8504213000201180000a976b8534210000201110000a976b8543210000201090000ab9876504213000a00980000ab9876534210000a00910000ab9876543210000a00890000ab9876543120000900640000ab9876543210000900620000ab9876543210000800460000a986b7452301000700260000a987b654321000060019)
private theorem source702 : table11.word 702 = 0x381c0064cce5b3 := by decide +kernel
private theorem verified702 : checkLocalExtensions 11 26 0x381c0064cce5b3 targets702 witnesses702 = true := by
  decide +kernel
private theorem indices702 : checkTargetIndices table12 targets702 [38, 78, 390, 847, 1274, 1293, 1461, 1474, 2168, 2180, 2191, 2203, 2204, 2205, 2206, 2207, 2208, 2209] = true := by
  decide +kernel
private theorem accepts702 : LocalRowAccepted (table11.word 702) :=
  acceptLocalRow source702 verified702 indices702

private def targets703 : Array ℕ := #[]
private def witnesses703 : ℕ × ℕ := (0, 0x0)
private theorem source703 : table11.word 703 = 0x403c0064cce5b3 := by decide +kernel
private theorem verified703 : checkLocalExtensions 11 26 0x403c0064cce5b3 targets703 witnesses703 = true := by
  decide +kernel
private theorem indices703 : checkTargetIndices table12 targets703 [] = true := by
  decide +kernel
private theorem accepts703 : LocalRowAccepted (table11.word 703) :=
  acceptLocalRow source703 verified703 indices703

private def targets704 : Array ℕ := #[]
private def witnesses704 : ℕ × ℕ := (0, 0x0)
private theorem source704 : table11.word 704 = 0x405c0064cce5b3 := by decide +kernel
private theorem verified704 : checkLocalExtensions 11 26 0x405c0064cce5b3 targets704 witnesses704 = true := by
  decide +kernel
private theorem indices704 : checkTargetIndices table12 targets704 [] = true := by
  decide +kernel
private theorem accepts704 : LocalRowAccepted (table11.word 704) :=
  acceptLocalRow source704 verified704 indices704

private def targets705 : Array ℕ := #[0xa36c08619e0499b3, 0x3c0092261992365b3, 0x203680261992365b3, 0x342244491992365b3, 0x204d09221992365b3, 0x20358026e00cce5b3, 0x3809c0e0e00cce5b3, 0x203680062632ce5b3, 0x204e80092632ce5b3, 0x10308dc0064cce5b3, 0x1030c5c0064cce5b3, 0x103113c0064cce5b3, 0x103381c0064cce5b3, 0x10340dc0064cce5b3, 0x104c0dc0064cce5b3, 0x11140dc0064cce5b3, 0x280c0dc0064cce5b3, 0x29040dc0064cce5b3, 0x2a040dc0064cce5b3, 0x2c040dc0064cce5b3]
private def witnesses705 : ℕ × ℕ := (44, 0x5430621a8b97000605c0000096a38b05274100030590000096a48b05273100030588000096a48b352701000305810000ba98765432100013058000004ba596873210000005600000ba9876543210001205400000ba98765432100011052000009a678b0524310001051800009a678b352401000105110000ba98765302140010051000009a678b452301000105090000ba9876540213001005080000ba98765432100010050100008b9a76543210000c04c000008963ab0527410004049000008964ab0527310004048800008964ab352701000404810000897ba65432100005046000008976ba5042130002041800008976ba5342100002041100008976ba543210000204090000ba9876543120000f02240000ba9876543210000f02220000ba9876504213000e02180000ba9876534210000e02110000ba9876543210000e02090000ba9876543210000d02060000ab9876543210000c01c00000a9638b052741000401900000a9648b052731000401880000a9648b352701000401810000a97b86543210000501600000a976b8504213000201180000a976b8534210000201110000a976b8543210000201090000ab9876504213000b00980000ab9876534210000b00910000ab9876543210000b00890000ab9876543120000a00640000ab9876543210000a00620000ab9876543210000900460000a986b7452301000800260000a987b654321000070019)
private theorem source705 : table11.word 705 = 0x40dc0064cce5b3 := by decide +kernel
private theorem verified705 : checkLocalExtensions 11 26 0x40dc0064cce5b3 targets705 witnesses705 = true := by
  decide +kernel
private theorem indices705 : checkTargetIndices table12 targets705 [53, 285, 392, 428, 849, 1276, 1293, 1463, 1476, 2169, 2181, 2192, 2204, 2210, 2211, 2212, 2213, 2214, 2215, 2216] = true := by
  decide +kernel
private theorem accepts705 : LocalRowAccepted (table11.word 705) :=
  acceptLocalRow source705 verified705 indices705

private def targets706 : Array ℕ := #[0x1cec08619e0499b3, 0x2230338970e0499b3, 0x204e80261992365b3, 0x208e80261992365b3, 0x211509221992365b3, 0x290509221992365b3, 0x204d8026e00cce5b3, 0x204e80062632ce5b3, 0x10488dc0064cce5b3, 0x1048c5c0064cce5b3, 0x104b81c0064cce5b3, 0x104c0dc0064cce5b3, 0x108c13c0064cce5b3, 0x288413c0064cce5b3, 0x2a0413c0064cce5b3]
private def witnesses706 : ℕ × ℕ := (37, 0x45ab96873210000105c000005986ba743210000005900000b89a67452301000e0580000049a7b8652301000005600000ba9876543210000e05400000b89a67452301000d05200000ba9876543210000d051000008b9a67452301000a04c00000896ba74523010006049000008972ab1436500005046000008975ab1436200004044400008975ab2436100004044200008967ba4153020003042400008967ba4253010003042200008967ba452301000204060000b89a67451302000c02240000b89a67452301000c02220000ba9876540213000c02180000ba9876543210000c021100008b9a67452301000b02090000ab9876543210000b02060000ab9876543210000a01c00000a9638b052741000501900000a9648b052731000401880000a9648b352701000401810000a97b86543210000601600000a976b8504213000301180000a976b8534210000301110000a976b85432100002010900008b9a674520310009009800008b9a674523010009009100008b9a67452301000800890000ab9876543120000900640000ab9876543210000900620000ab987654321000080046000089a6b7452301000700260000a987b654321000070019)
private theorem source706 : table11.word 706 = 0x413c0064cce5b3 := by decide +kernel
private theorem verified706 : checkLocalExtensions 11 26 0x413c0064cce5b3 targets706 witnesses706 = true := by
  decide +kernel
private theorem indices706 : checkTargetIndices table12 targets706 [47, 78, 393, 394, 851, 855, 1277, 1464, 2170, 2182, 2205, 2211, 2217, 2218, 2219] = true := by
  decide +kernel
private theorem accepts706 : LocalRowAccepted (table11.word 706) :=
  acceptLocalRow source706 verified706 indices706

private def targets707 : Array ℕ := #[]
private def witnesses707 : ℕ × ℕ := (0, 0x0)
private theorem source707 : table11.word 707 = 0x441c0064cce5b3 := by decide +kernel
private theorem verified707 : checkLocalExtensions 11 26 0x441c0064cce5b3 targets707 witnesses707 = true := by
  decide +kernel
private theorem indices707 : checkTargetIndices table12 targets707 [] = true := by
  decide +kernel
private theorem accepts707 : LocalRowAccepted (table11.word 707) :=
  acceptLocalRow source707 verified707 indices707

theorem localBlock58 (i : ℕ) (hi : 696 ≤ i ∧ i < 708) :
    LocalRowAccepted (table11.word i) := by
  by_cases h696 : i = 696
  · rw [h696]; exact accepts696
  by_cases h697 : i = 697
  · rw [h697]; exact accepts697
  by_cases h698 : i = 698
  · rw [h698]; exact accepts698
  by_cases h699 : i = 699
  · rw [h699]; exact accepts699
  by_cases h700 : i = 700
  · rw [h700]; exact accepts700
  by_cases h701 : i = 701
  · rw [h701]; exact accepts701
  by_cases h702 : i = 702
  · rw [h702]; exact accepts702
  by_cases h703 : i = 703
  · rw [h703]; exact accepts703
  by_cases h704 : i = 704
  · rw [h704]; exact accepts704
  by_cases h705 : i = 705
  · rw [h705]; exact accepts705
  by_cases h706 : i = 706
  · rw [h706]; exact accepts706
  rw [show i = 707 by omega]; exact accepts707
end Erdos23Residual25D12
