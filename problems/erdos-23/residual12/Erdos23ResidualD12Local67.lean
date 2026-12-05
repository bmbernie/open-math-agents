import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets792 : Array ℕ := #[]
private def witnesses792 : ℕ × ℕ := (0, 0x0)
private theorem source792 : table11.word 792 = 0x20281464cce5b3 := by decide +kernel
private theorem verified792 : checkLocalExtensions 11 26 0x20281464cce5b3 targets792 witnesses792 = true := by
  decide +kernel
private theorem indices792 : checkTargetIndices table12 targets792 [] = true := by
  decide +kernel
private theorem accepts792 : LocalRowAccepted (table11.word 792) :=
  acceptLocalRow source792 verified792 indices792

private def targets793 : Array ℕ := #[]
private def witnesses793 : ℕ × ℕ := (0, 0x0)
private theorem source793 : table11.word 793 = 0x21081464cce5b3 := by decide +kernel
private theorem verified793 : checkLocalExtensions 11 26 0x21081464cce5b3 targets793 witnesses793 = true := by
  decide +kernel
private theorem indices793 : checkTargetIndices table12 targets793 [] = true := by
  decide +kernel
private theorem accepts793 : LocalRowAccepted (table11.word 793) :=
  acceptLocalRow source793 verified793 indices793

private def targets794 : Array ℕ := #[]
private def witnesses794 : ℕ × ℕ := (0, 0x0)
private theorem source794 : table11.word 794 = 0x24081464cce5b3 := by decide +kernel
private theorem verified794 : checkLocalExtensions 11 26 0x24081464cce5b3 targets794 witnesses794 = true := by
  decide +kernel
private theorem indices794 : checkTargetIndices table12 targets794 [] = true := by
  decide +kernel
private theorem accepts794 : LocalRowAccepted (table11.word 794) :=
  acceptLocalRow source794 verified794 indices794

private def targets795 : Array ℕ := #[]
private def witnesses795 : ℕ × ℕ := (0, 0x0)
private theorem source795 : table11.word 795 = 0x30081464cce5b3 := by decide +kernel
private theorem verified795 : checkLocalExtensions 11 26 0x30081464cce5b3 targets795 witnesses795 = true := by
  decide +kernel
private theorem indices795 : checkTargetIndices table12 targets795 [] = true := by
  decide +kernel
private theorem accepts795 : LocalRowAccepted (table11.word 795) :=
  acceptLocalRow source795 verified795 indices795

private def targets796 : Array ℕ := #[]
private def witnesses796 : ℕ × ℕ := (0, 0x0)
private theorem source796 : table11.word 796 = 0x40481464cce5b3 := by decide +kernel
private theorem verified796 : checkLocalExtensions 11 26 0x40481464cce5b3 targets796 witnesses796 = true := by
  decide +kernel
private theorem indices796 : checkTargetIndices table12 targets796 [] = true := by
  decide +kernel
private theorem accepts796 : LocalRowAccepted (table11.word 796) :=
  acceptLocalRow source796 verified796 indices796

private def targets797 : Array ℕ := #[]
private def witnesses797 : ℕ × ℕ := (0, 0x0)
private theorem source797 : table11.word 797 = 0x41081464cce5b3 := by decide +kernel
private theorem verified797 : checkLocalExtensions 11 26 0x41081464cce5b3 targets797 witnesses797 = true := by
  decide +kernel
private theorem indices797 : checkTargetIndices table12 targets797 [] = true := by
  decide +kernel
private theorem accepts797 : LocalRowAccepted (table11.word 797) :=
  acceptLocalRow source797 verified797 indices797

private def targets798 : Array ℕ := #[]
private def witnesses798 : ℕ × ℕ := (0, 0x0)
private theorem source798 : table11.word 798 = 0x44081464cce5b3 := by decide +kernel
private theorem verified798 : checkLocalExtensions 11 26 0x44081464cce5b3 targets798 witnesses798 = true := by
  decide +kernel
private theorem indices798 : checkTargetIndices table12 targets798 [] = true := by
  decide +kernel
private theorem accepts798 : LocalRowAccepted (table11.word 798) :=
  acceptLocalRow source798 verified798 indices798

private def targets799 : Array ℕ := #[]
private def witnesses799 : ℕ × ℕ := (0, 0x0)
private theorem source799 : table11.word 799 = 0x48081464cce5b3 := by decide +kernel
private theorem verified799 : checkLocalExtensions 11 26 0x48081464cce5b3 targets799 witnesses799 = true := by
  decide +kernel
private theorem indices799 : checkTargetIndices table12 targets799 [] = true := by
  decide +kernel
private theorem accepts799 : LocalRowAccepted (table11.word 799) :=
  acceptLocalRow source799 verified799 indices799

private def targets800 : Array ℕ := #[]
private def witnesses800 : ℕ × ℕ := (0, 0x0)
private theorem source800 : table11.word 800 = 0x60081464cce5b3 := by decide +kernel
private theorem verified800 : checkLocalExtensions 11 26 0x60081464cce5b3 targets800 witnesses800 = true := by
  decide +kernel
private theorem indices800 : checkTargetIndices table12 targets800 [] = true := by
  decide +kernel
private theorem accepts800 : LocalRowAccepted (table11.word 800) :=
  acceptLocalRow source800 verified800 indices800

private def targets801 : Array ℕ := #[0x230413221992365b3, 0x230423221992365b3, 0x28141226e00cce5b3, 0x304202462632ce5b3, 0x302085092632ce5b3, 0x30408d81424cce5b3, 0x3040c981424cce5b3, 0x28410262464cce5b3, 0x44e1081464cce5b3, 0x48e1081464cce5b3, 0x4c61081464cce5b3, 0xc0e1081464cce5b3, 0xc861081464cce5b3, 0x18461081464cce5b3, 0x18861081464cce5b3, 0x19061081464cce5b3]
private def witnesses801 : ℕ × ℕ := (34, 0xb9a785640213000f04c00000b9a785640213000e04900000b9a785640213000d0481000097ab852401630006046000009754ba0168320001044400009754ba02683100010442000097ab8564012300050424000097ab85640213000504220000975ab83624010002041100009754ba062831000004060000ba9876543210000f03200000ba9876543210000e03100000ba9876543210000d03080000a89b76243150000602600000a89b76543120000502440000a89b76543210000502420000a864b9315702000102240000a864b9325701000102220000a869b7052431000202180000a864b9352701000002060000ba9876543210000c01900000b9a785640213000b01880000ba9876543210000b01810000b9a785640213000901180000b9a785640213000a01110000b9a785640213000801090000ba9876543210000a00980000ba9876543210000900910000ba9876543210000800890000a9b876543120000700640000a9b8765432100007006200009a75b8462031000400460000a986b7452301000400260000a987b654321000030019)
private theorem source801 : table11.word 801 = 0x61081464cce5b3 := by decide +kernel
private theorem verified801 : checkLocalExtensions 11 26 0x61081464cce5b3 targets801 witnesses801 = true := by
  decide +kernel
private theorem indices801 : checkTargetIndices table12 targets801 [800, 817, 1272, 1687, 1941, 2238, 2252, 2309, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400] = true := by
  decide +kernel
private theorem accepts801 : LocalRowAccepted (table11.word 801) :=
  acceptLocalRow source801 verified801 indices801

private def targets802 : Array ℕ := #[0x228413221992365b3, 0x224423221992365b3, 0x28841226e00cce5b3, 0x310202462632ce5b3, 0x308085092632ce5b3, 0x301281092632ce5b3, 0x30088dc0064cce5b3, 0x3008c5c0064cce5b3, 0x301113c0064cce5b3, 0x310113c0064cce5b3, 0x31008d81424cce5b3, 0x3010c981424cce5b3, 0x29010262464cce5b3, 0x19061081464cce5b3, 0x44e4081464cce5b3, 0x4c64081464cce5b3, 0x84e4081464cce5b3, 0x8c64081464cce5b3, 0xc0e4081464cce5b3, 0xc464081464cce5b3, 0x19064081464cce5b3, 0x240e4081464cce5b3, 0x24464081464cce5b3, 0x26064081464cce5b3]
private def witnesses802 : ℕ × ℕ := (34, 0xba9876543210001704c00000ba9876534210001604900000ba9876543210001604880000ba987654321000150481000097ab8514362000070444000097ab8524361000070442000097ab5806243100090418000097ab5836240100080411000097ab5846230100080409000097ab85643210000604060000ba9876543210001403200000ab9876534210000d03100000ab9876543210000d03080000a89b76243150000b02600000a89b76543120000a02440000a89b76543210000a02420000a864b9315702000102240000a864b9325701000102220000a869b7052431000202180000a864b9352701000002060000ba9876534210001301900000ba9876543210001301880000ba9876543210001201810000ba9876543210001101180000ba9876534210001001110000ba9876543210001001090000ba9876543210000f00980000ba9876534210000e00910000ba9876543210000e00890000a9b876543120000c00640000a9b876543210000c006200009a75b8462301000500460000a986b7452301000400260000a987b654321000030019)
private theorem source802 : table11.word 802 = 0x64081464cce5b3 := by decide +kernel
private theorem verified802 : checkLocalExtensions 11 26 0x64081464cce5b3 targets802 witnesses802 = true := by
  decide +kernel
private theorem indices802 : checkTargetIndices table12 targets802 [799, 816, 1273, 1688, 1942, 1981, 2176, 2188, 2200, 2202, 2239, 2251, 2310, 2400, 2401, 2402, 2403, 2404, 2405, 2406, 2407, 2408, 2409, 2410] = true := by
  decide +kernel
private theorem accepts802 : LocalRowAccepted (table11.word 802) :=
  acceptLocalRow source802 verified802 indices802

private def targets803 : Array ℕ := #[]
private def witnesses803 : ℕ × ℕ := (0, 0x0)
private theorem source803 : table11.word 803 = 0x289464cce5b3 := by decide +kernel
private theorem verified803 : checkLocalExtensions 11 26 0x289464cce5b3 targets803 witnesses803 = true := by
  decide +kernel
private theorem indices803 : checkTargetIndices table12 targets803 [] = true := by
  decide +kernel
private theorem accepts803 : LocalRowAccepted (table11.word 803) :=
  acceptLocalRow source803 verified803 indices803

theorem localBlock66 (i : ℕ) (hi : 792 ≤ i ∧ i < 804) :
    LocalRowAccepted (table11.word i) := by
  by_cases h792 : i = 792
  · rw [h792]; exact accepts792
  by_cases h793 : i = 793
  · rw [h793]; exact accepts793
  by_cases h794 : i = 794
  · rw [h794]; exact accepts794
  by_cases h795 : i = 795
  · rw [h795]; exact accepts795
  by_cases h796 : i = 796
  · rw [h796]; exact accepts796
  by_cases h797 : i = 797
  · rw [h797]; exact accepts797
  by_cases h798 : i = 798
  · rw [h798]; exact accepts798
  by_cases h799 : i = 799
  · rw [h799]; exact accepts799
  by_cases h800 : i = 800
  · rw [h800]; exact accepts800
  by_cases h801 : i = 801
  · rw [h801]; exact accepts801
  by_cases h802 : i = 802
  · rw [h802]; exact accepts802
  rw [show i = 803 by omega]; exact accepts803
end Erdos23Residual25D12
