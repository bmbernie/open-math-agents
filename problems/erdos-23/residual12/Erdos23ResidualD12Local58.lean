import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets684 : Array ℕ := #[]
private def witnesses684 : ℕ × ℕ := (0, 0x0)
private theorem source684 : table11.word 684 = 0x70060064cce5b3 := by decide +kernel
private theorem verified684 : checkLocalExtensions 11 26 0x70060064cce5b3 targets684 witnesses684 = true := by
  decide +kernel
private theorem indices684 : checkTargetIndices table12 targets684 [] = true := by
  decide +kernel
private theorem accepts684 : LocalRowAccepted (table11.word 684) :=
  acceptLocalRow source684 verified684 indices684

private def targets685 : Array ℕ := #[]
private def witnesses685 : ℕ × ℕ := (0, 0x0)
private theorem source685 : table11.word 685 = 0x68081064cce5b3 := by decide +kernel
private theorem verified685 : checkLocalExtensions 11 26 0x68081064cce5b3 targets685 witnesses685 = true := by
  decide +kernel
private theorem indices685 : checkTargetIndices table12 targets685 [] = true := by
  decide +kernel
private theorem accepts685 : LocalRowAccepted (table11.word 685) :=
  acceptLocalRow source685 verified685 indices685

private def targets686 : Array ℕ := #[]
private def witnesses686 : ℕ × ℕ := (0, 0x0)
private theorem source686 : table11.word 686 = 0x602c0064cce5b3 := by decide +kernel
private theorem verified686 : checkLocalExtensions 11 26 0x602c0064cce5b3 targets686 witnesses686 = true := by
  decide +kernel
private theorem indices686 : checkTargetIndices table12 targets686 [] = true := by
  decide +kernel
private theorem accepts686 : LocalRowAccepted (table11.word 686) :=
  acceptLocalRow source686 verified686 indices686

private def targets687 : Array ℕ := #[]
private def witnesses687 : ℕ × ℕ := (0, 0x0)
private theorem source687 : table11.word 687 = 0x640c0064cce5b3 := by decide +kernel
private theorem verified687 : checkLocalExtensions 11 26 0x640c0064cce5b3 targets687 witnesses687 = true := by
  decide +kernel
private theorem indices687 : checkTargetIndices table12 targets687 [] = true := by
  decide +kernel
private theorem accepts687 : LocalRowAccepted (table11.word 687) :=
  acceptLocalRow source687 verified687 indices687

private def targets688 : Array ℕ := #[]
private def witnesses688 : ℕ × ℕ := (0, 0x0)
private theorem source688 : table11.word 688 = 0xdc0064cce5b3 := by decide +kernel
private theorem verified688 : checkLocalExtensions 11 26 0xdc0064cce5b3 targets688 witnesses688 = true := by
  decide +kernel
private theorem indices688 : checkTargetIndices table12 targets688 [] = true := by
  decide +kernel
private theorem accepts688 : LocalRowAccepted (table11.word 688) :=
  acceptLocalRow source688 verified688 indices688

private def targets689 : Array ℕ := #[]
private def witnesses689 : ℕ × ℕ := (0, 0x0)
private theorem source689 : table11.word 689 = 0x13c0064cce5b3 := by decide +kernel
private theorem verified689 : checkLocalExtensions 11 26 0x13c0064cce5b3 targets689 witnesses689 = true := by
  decide +kernel
private theorem indices689 : checkTargetIndices table12 targets689 [] = true := by
  decide +kernel
private theorem accepts689 : LocalRowAccepted (table11.word 689) :=
  acceptLocalRow source689 verified689 indices689

private def targets690 : Array ℕ := #[]
private def witnesses690 : ℕ × ℕ := (0, 0x0)
private theorem source690 : table11.word 690 = 0x45c0064cce5b3 := by decide +kernel
private theorem verified690 : checkLocalExtensions 11 26 0x45c0064cce5b3 targets690 witnesses690 = true := by
  decide +kernel
private theorem indices690 : checkTargetIndices table12 targets690 [] = true := by
  decide +kernel
private theorem accepts690 : LocalRowAccepted (table11.word 690) :=
  acceptLocalRow source690 verified690 indices690

private def targets691 : Array ℕ := #[]
private def witnesses691 : ℕ × ℕ := (0, 0x0)
private theorem source691 : table11.word 691 = 0x85c0064cce5b3 := by decide +kernel
private theorem verified691 : checkLocalExtensions 11 26 0x85c0064cce5b3 targets691 witnesses691 = true := by
  decide +kernel
private theorem indices691 : checkTargetIndices table12 targets691 [] = true := by
  decide +kernel
private theorem accepts691 : LocalRowAccepted (table11.word 691) :=
  acceptLocalRow source691 verified691 indices691

private def targets692 : Array ℕ := #[0x1a020c261992365b3, 0x142413221992365b3, 0x248413221992365b3, 0x16008c26e00cce5b3, 0x23680062632ce5b3, 0x84e80092632ce5b3, 0x308013092632ce5b3, 0x3108dc0064cce5b3, 0x4488dc0064cce5b3, 0xe008dc0064cce5b3, 0x10308dc0064cce5b3, 0x10488dc0064cce5b3, 0x11108dc0064cce5b3, 0x20488dc0064cce5b3, 0x24088dc0064cce5b3, 0x29008dc0064cce5b3, 0x2c008dc0064cce5b3, 0x30088dc0064cce5b3, 0x31008dc0064cce5b3]
private def witnesses692 : ℕ × ℕ := (37, 0xba9876543210001206200000ba9876530214001106100000ba9876540213001106080000ba9876543210001106010000ba9876543210001005800000ba9876543210000f0520000097538b062a4100020510000097548b062a3100020508000097548b362a01000205010000ba9876530214000e04900000ba9876540213000e04880000ba9876543210000e04810000ba9876504213000d04180000ba9876534210000d04110000ba9876543210000d04090000ba9876543120000c02240000ba9876543210000c02220000ba9876504213000b02180000ba9876534210000b02110000ba9876543210000b02090000ba9876543210000a02060000ba9876543210000901c000009a638b0527410001019000009a648b0527310001018800009a648b3527010001018100009a7b865432100003016000009a76b85042130000011800009a76b85342100000011100009a76b8543210000001090000ba9876504213000800980000ba9876534210000800910000ba9876543210000800890000ba9876543120000700640000ba98765432100007006200009875ba462301000600460000a986b7452301000500260000a987b654321000040019)
private theorem source692 : table11.word 692 = 0x8dc0064cce5b3 := by decide +kernel
private theorem verified692 : checkLocalExtensions 11 26 0x8dc0064cce5b3 targets692 witnesses692 = true := by
  decide +kernel
private theorem indices692 : checkTargetIndices table12 targets692 [313, 794, 803, 1233, 1453, 1471, 1937, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177] = true := by
  decide +kernel
private theorem accepts692 : LocalRowAccepted (table11.word 692) :=
  acceptLocalRow source692 verified692 indices692

private def targets693 : Array ℕ := #[]
private def witnesses693 : ℕ × ℕ := (0, 0x0)
private theorem source693 : table11.word 693 = 0xc1c0064cce5b3 := by decide +kernel
private theorem verified693 : checkLocalExtensions 11 26 0xc1c0064cce5b3 targets693 witnesses693 = true := by
  decide +kernel
private theorem indices693 : checkTargetIndices table12 targets693 [] = true := by
  decide +kernel
private theorem accepts693 : LocalRowAccepted (table11.word 693) :=
  acceptLocalRow source693 verified693 indices693

private def targets694 : Array ℕ := #[0x1a0244261992365b3, 0x142423221992365b3, 0x1600c426e00cce5b3, 0x31680062632ce5b3, 0x88e80092632ce5b3, 0x308203092632ce5b3, 0x3108dc0064cce5b3, 0x11108dc0064cce5b3, 0x320c5c0064cce5b3, 0x448c5c0064cce5b3, 0xe00c5c0064cce5b3, 0x1030c5c0064cce5b3, 0x1048c5c0064cce5b3, 0x1120c5c0064cce5b3, 0x2048c5c0064cce5b3, 0x2408c5c0064cce5b3, 0x2808c5c0064cce5b3, 0x2c00c5c0064cce5b3, 0x3008c5c0064cce5b3, 0x3020c5c0064cce5b3]
private def witnesses694 : ℕ × ℕ := (36, 0xba9876530214001206100000ba9876540213001206080000ba9876543210001306040000ba9876543210001206010000ba9876543210001105800000ba9876530214001005100000ba9876540213001005080000ba9876543210001005010000ba9876530214000f04900000ba9876540213000f04880000ba9876543210000f04810000ba9876504213000e04180000ba9876534210000e04110000ba9876543210000e04090000ba9876543210000d022400008a9b76243510000702220000ba9876504213000c02180000ba9876534210000c02110000ba9876543210000c02090000ba9876543210000b02060000ba9876543210000a01c000009a638b0527410001019000009a648b0527310001018800009a648b3527010001018100009a7b865432100002016000009a76b85042130000011800009a76b85342100000011100009a76b8543210000001090000ba9876504213000900980000ba9876534210000900910000ba9876543210000900890000ba98765432100008006400009872ba465301000500620000ab9876543210000600460000a986b7452301000400260000a987b654321000030019)
private theorem source694 : table11.word 694 = 0xc5c0064cce5b3 := by decide +kernel
private theorem verified694 : checkLocalExtensions 11 26 0xc5c0064cce5b3 targets694 witnesses694 = true := by
  decide +kernel
private theorem indices694 : checkTargetIndices table12 targets694 [329, 811, 1240, 1454, 1472, 1946, 2166, 2171, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2187, 2188, 2189] = true := by
  decide +kernel
private theorem accepts694 : LocalRowAccepted (table11.word 694) :=
  acceptLocalRow source694 verified694 indices694

private def targets695 : Array ℕ := #[]
private def witnesses695 : ℕ × ℕ := (0, 0x0)
private theorem source695 : table11.word 695 = 0x103c0064cce5b3 := by decide +kernel
private theorem verified695 : checkLocalExtensions 11 26 0x103c0064cce5b3 targets695 witnesses695 = true := by
  decide +kernel
private theorem indices695 : checkTargetIndices table12 targets695 [] = true := by
  decide +kernel
private theorem accepts695 : LocalRowAccepted (table11.word 695) :=
  acceptLocalRow source695 verified695 indices695

theorem localBlock57 (i : ℕ) (hi : 684 ≤ i ∧ i < 696) :
    LocalRowAccepted (table11.word i) := by
  by_cases h684 : i = 684
  · rw [h684]; exact accepts684
  by_cases h685 : i = 685
  · rw [h685]; exact accepts685
  by_cases h686 : i = 686
  · rw [h686]; exact accepts686
  by_cases h687 : i = 687
  · rw [h687]; exact accepts687
  by_cases h688 : i = 688
  · rw [h688]; exact accepts688
  by_cases h689 : i = 689
  · rw [h689]; exact accepts689
  by_cases h690 : i = 690
  · rw [h690]; exact accepts690
  by_cases h691 : i = 691
  · rw [h691]; exact accepts691
  by_cases h692 : i = 692
  · rw [h692]; exact accepts692
  by_cases h693 : i = 693
  · rw [h693]; exact accepts693
  by_cases h694 : i = 694
  · rw [h694]; exact accepts694
  rw [show i = 695 by omega]; exact accepts695
end Erdos23Residual25D12
