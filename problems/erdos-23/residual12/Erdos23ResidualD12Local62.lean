import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets732 : Array ℕ := #[]
private def witnesses732 : ℕ × ℕ := (0, 0x0)
private theorem source732 : table11.word 732 = 0x18006464cce5b3 := by decide +kernel
private theorem verified732 : checkLocalExtensions 11 26 0x18006464cce5b3 targets732 witnesses732 = true := by
  decide +kernel
private theorem indices732 : checkTargetIndices table12 targets732 [] = true := by
  decide +kernel
private theorem accepts732 : LocalRowAccepted (table11.word 732) :=
  acceptLocalRow source732 verified732 indices732

private def targets733 : Array ℕ := #[]
private def witnesses733 : ℕ × ℕ := (0, 0x0)
private theorem source733 : table11.word 733 = 0x30006464cce5b3 := by decide +kernel
private theorem verified733 : checkLocalExtensions 11 26 0x30006464cce5b3 targets733 witnesses733 = true := by
  decide +kernel
private theorem indices733 : checkTargetIndices table12 targets733 [] = true := by
  decide +kernel
private theorem accepts733 : LocalRowAccepted (table11.word 733) :=
  acceptLocalRow source733 verified733 indices733

private def targets734 : Array ℕ := #[]
private def witnesses734 : ℕ × ℕ := (0, 0x0)
private theorem source734 : table11.word 734 = 0x40206464cce5b3 := by decide +kernel
private theorem verified734 : checkLocalExtensions 11 26 0x40206464cce5b3 targets734 witnesses734 = true := by
  decide +kernel
private theorem indices734 : checkTargetIndices table12 targets734 [] = true := by
  decide +kernel
private theorem accepts734 : LocalRowAccepted (table11.word 734) :=
  acceptLocalRow source734 verified734 indices734

private def targets735 : Array ℕ := #[]
private def witnesses735 : ℕ × ℕ := (0, 0x0)
private theorem source735 : table11.word 735 = 0x44006464cce5b3 := by decide +kernel
private theorem verified735 : checkLocalExtensions 11 26 0x44006464cce5b3 targets735 witnesses735 = true := by
  decide +kernel
private theorem indices735 : checkTargetIndices table12 targets735 [] = true := by
  decide +kernel
private theorem accepts735 : LocalRowAccepted (table11.word 735) :=
  acceptLocalRow source735 verified735 indices735

private def targets736 : Array ℕ := #[]
private def witnesses736 : ℕ × ℕ := (0, 0x0)
private theorem source736 : table11.word 736 = 0x50006464cce5b3 := by decide +kernel
private theorem verified736 : checkLocalExtensions 11 26 0x50006464cce5b3 targets736 witnesses736 = true := by
  decide +kernel
private theorem indices736 : checkTargetIndices table12 targets736 [] = true := by
  decide +kernel
private theorem accepts736 : LocalRowAccepted (table11.word 736) :=
  acceptLocalRow source736 verified736 indices736

private def targets737 : Array ℕ := #[0x32020c261992365b3, 0x242413221992365b3, 0x34008c26e00cce5b3, 0x38000c462632ce5b3, 0x320013092632ce5b3, 0x2c008dc0064cce5b3, 0x3170006464cce5b3, 0x44f0006464cce5b3, 0xc0f0006464cce5b3, 0x1c070006464cce5b3, 0x20370006464cce5b3, 0x204f0006464cce5b3, 0x21170006464cce5b3, 0x23070006464cce5b3]
private def witnesses737 : ℕ × ℕ := (36, 0xba9876543210000d04600000ba9785643120000c04440000ba9785643210000c04420000ba9876543120000c04240000ba9876543210000c04220000ba9876504213000b04180000ba9876534210000b04110000ba9876543210000b04090000ba9876543210000a04060000ba9876543210000903800000a7b985643210000503200000a7539b062841000103100000a7549b062831000103080000a7549b362801000103010000a8b976543210000502c00000a8639b052741000102900000a8649b052731000102880000a8649b352701000102810000a87b96543210000202600000a876b9504213000002180000a876b9534210000002110000a876b9543210000002090000ba9876530214000801900000ba9876540213000801880000ba9876543210000801810000ba9785604213000701180000ba9785634210000701110000ba9785643210000701090000ba9876504213000700980000ba9876534210000700910000ba9876543210000700890000ba9876543120000600640000ba9876543210000600620000a975b8462301000400460000a986b7452301000400260000a987b654321000030019)
private theorem source737 : table11.word 737 = 0x70006464cce5b3 := by decide +kernel
private theorem verified737 : checkLocalExtensions 11 26 0x70006464cce5b3 targets737 witnesses737 = true := by
  decide +kernel
private theorem indices737 : checkTargetIndices table12 targets737 [317, 802, 1236, 1602, 1938, 2175, 2267, 2268, 2269, 2270, 2271, 2272, 2273, 2274] = true := by
  decide +kernel
private theorem accepts737 : LocalRowAccepted (table11.word 737) :=
  acceptLocalRow source737 verified737 indices737

private def targets738 : Array ℕ := #[]
private def witnesses738 : ℕ × ℕ := (0, 0x0)
private theorem source738 : table11.word 738 = 0x1209464cce5b3 := by decide +kernel
private theorem verified738 : checkLocalExtensions 11 26 0x1209464cce5b3 targets738 witnesses738 = true := by
  decide +kernel
private theorem indices738 : checkTargetIndices table12 targets738 [] = true := by
  decide +kernel
private theorem accepts738 : LocalRowAccepted (table11.word 738) :=
  acceptLocalRow source738 verified738 indices738

private def targets739 : Array ℕ := #[]
private def witnesses739 : ℕ × ℕ := (0, 0x0)
private theorem source739 : table11.word 739 = 0x2209464cce5b3 := by decide +kernel
private theorem verified739 : checkLocalExtensions 11 26 0x2209464cce5b3 targets739 witnesses739 = true := by
  decide +kernel
private theorem indices739 : checkTargetIndices table12 targets739 [] = true := by
  decide +kernel
private theorem accepts739 : LocalRowAccepted (table11.word 739) :=
  acceptLocalRow source739 verified739 indices739

private def targets740 : Array ℕ := #[]
private def witnesses740 : ℕ × ℕ := (0, 0x0)
private theorem source740 : table11.word 740 = 0x4409464cce5b3 := by decide +kernel
private theorem verified740 : checkLocalExtensions 11 26 0x4409464cce5b3 targets740 witnesses740 = true := by
  decide +kernel
private theorem indices740 : checkTargetIndices table12 targets740 [] = true := by
  decide +kernel
private theorem accepts740 : LocalRowAccepted (table11.word 740) :=
  acceptLocalRow source740 verified740 indices740

private def targets741 : Array ℕ := #[]
private def witnesses741 : ℕ × ℕ := (0, 0x0)
private theorem source741 : table11.word 741 = 0xc009464cce5b3 := by decide +kernel
private theorem verified741 : checkLocalExtensions 11 26 0xc009464cce5b3 targets741 witnesses741 = true := by
  decide +kernel
private theorem indices741 : checkTargetIndices table12 targets741 [] = true := by
  decide +kernel
private theorem accepts741 : LocalRowAccepted (table11.word 741) :=
  acceptLocalRow source741 verified741 indices741

private def targets742 : Array ℕ := #[]
private def witnesses742 : ℕ × ℕ := (0, 0x0)
private theorem source742 : table11.word 742 = 0x10209464cce5b3 := by decide +kernel
private theorem verified742 : checkLocalExtensions 11 26 0x10209464cce5b3 targets742 witnesses742 = true := by
  decide +kernel
private theorem indices742 : checkTargetIndices table12 targets742 [] = true := by
  decide +kernel
private theorem accepts742 : LocalRowAccepted (table11.word 742) :=
  acceptLocalRow source742 verified742 indices742

private def targets743 : Array ℕ := #[]
private def witnesses743 : ℕ × ℕ := (0, 0x0)
private theorem source743 : table11.word 743 = 0x12009464cce5b3 := by decide +kernel
private theorem verified743 : checkLocalExtensions 11 26 0x12009464cce5b3 targets743 witnesses743 = true := by
  decide +kernel
private theorem indices743 : checkTargetIndices table12 targets743 [] = true := by
  decide +kernel
private theorem accepts743 : LocalRowAccepted (table11.word 743) :=
  acceptLocalRow source743 verified743 indices743

theorem localBlock61 (i : ℕ) (hi : 732 ≤ i ∧ i < 744) :
    LocalRowAccepted (table11.word i) := by
  by_cases h732 : i = 732
  · rw [h732]; exact accepts732
  by_cases h733 : i = 733
  · rw [h733]; exact accepts733
  by_cases h734 : i = 734
  · rw [h734]; exact accepts734
  by_cases h735 : i = 735
  · rw [h735]; exact accepts735
  by_cases h736 : i = 736
  · rw [h736]; exact accepts736
  by_cases h737 : i = 737
  · rw [h737]; exact accepts737
  by_cases h738 : i = 738
  · rw [h738]; exact accepts738
  by_cases h739 : i = 739
  · rw [h739]; exact accepts739
  by_cases h740 : i = 740
  · rw [h740]; exact accepts740
  by_cases h741 : i = 741
  · rw [h741]; exact accepts741
  by_cases h742 : i = 742
  · rw [h742]; exact accepts742
  rw [show i = 743 by omega]; exact accepts743
end Erdos23Residual25D12
