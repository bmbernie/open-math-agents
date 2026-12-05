import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets708 : Array ℕ := #[0xa37047019e0499b3, 0x3c00a2261992365b3, 0x211680261992365b3, 0x342244511992365b3, 0x208d09221992365b3, 0x21158026e00cce5b3, 0x211680062632ce5b3, 0x208e80092632ce5b3, 0x11108dc0064cce5b3, 0x1120c5c0064cce5b3, 0x111113c0064cce5b3, 0x111381c0064cce5b3, 0x11140dc0064cce5b3, 0x108c13c0064cce5b3, 0x112445c0064cce5b3, 0x280c45c0064cce5b3, 0x2a0445c0064cce5b3, 0x2c0445c0064cce5b3]
private def witnesses708 : ℕ × ℕ := (42, 0x4ab596873210000005c0000096a38b05274100030590000096a48b05273100030588000096a48b352701000305810000ba9876543210001105800000ba98765432100010054000009a678b0524310001051800009a678b352401000105110000ba9876530214000f051000009a678b452301000105090000ba9876540213000f05080000ba9876543210000f050100008b9a76243510000b04c000008963ab0257410004049000008964ab0257310004048800008964ab325701000404810000897ba62435100005044400008976ba2045130002041800008976ba2345100002041100008976ba243510000204090000ba9876543210000e022400008b9a76243510000c02220000a89b67052431000d02180000a89b67352401000d02110000a89b67452301000d02090000ab9876543210000c02060000ab9876543210000b01c00000a9638b052741000401900000a9648b052731000401880000a9648b352701000401810000a97b86543210000501600000a976b8504213000201180000a976b8534210000201110000a976b8543210000201090000ab9876504213000a00980000ab9876534210000a00910000ab9876543210000a00890000ab98765431200009006400008b9a76243510000800620000ab9876543210000800460000a986b7452301000700260000a987b654321000060019)
private theorem source708 : table11.word 708 = 0x445c0064cce5b3 := by decide +kernel
private theorem verified708 : checkLocalExtensions 11 26 0x445c0064cce5b3 targets708 witnesses708 = true := by
  decide +kernel
private theorem indices708 : checkTargetIndices table12 targets708 [38, 304, 395, 542, 850, 1278, 1465, 1477, 2171, 2183, 2193, 2206, 2212, 2217, 2220, 2221, 2222, 2223] = true := by
  decide +kernel
private theorem accepts708 : LocalRowAccepted (table11.word 708) :=
  acceptLocalRow source708 verified708 indices708

private def targets709 : Array ℕ := #[]
private def witnesses709 : ℕ × ℕ := (0, 0x0)
private theorem source709 : table11.word 709 = 0x70042424cce5b3 := by decide +kernel
private theorem verified709 : checkLocalExtensions 11 26 0x70042424cce5b3 targets709 witnesses709 = true := by
  decide +kernel
private theorem indices709 : checkTargetIndices table12 targets709 [] = true := by
  decide +kernel
private theorem accepts709 : LocalRowAccepted (table11.word 709) :=
  acceptLocalRow source709 verified709 indices709

private def targets710 : Array ℕ := #[]
private def witnesses710 : ℕ × ℕ := (0, 0x0)
private theorem source710 : table11.word 710 = 0x70044424cce5b3 := by decide +kernel
private theorem verified710 : checkLocalExtensions 11 26 0x70044424cce5b3 targets710 witnesses710 = true := by
  decide +kernel
private theorem indices710 : checkTargetIndices table12 targets710 [] = true := by
  decide +kernel
private theorem accepts710 : LocalRowAccepted (table11.word 710) :=
  acceptLocalRow source710 verified710 indices710

private def targets711 : Array ℕ := #[]
private def witnesses711 : ℕ × ℕ := (0, 0x0)
private theorem source711 : table11.word 711 = 0x60881424cce5b3 := by decide +kernel
private theorem verified711 : checkLocalExtensions 11 26 0x60881424cce5b3 targets711 witnesses711 = true := by
  decide +kernel
private theorem indices711 : checkTargetIndices table12 targets711 [] = true := by
  decide +kernel
private theorem accepts711 : LocalRowAccepted (table11.word 711) :=
  acceptLocalRow source711 verified711 indices711

private def targets712 : Array ℕ := #[]
private def witnesses712 : ℕ × ℕ := (0, 0x0)
private theorem source712 : table11.word 712 = 0x602c0424cce5b3 := by decide +kernel
private theorem verified712 : checkLocalExtensions 11 26 0x602c0424cce5b3 targets712 witnesses712 = true := by
  decide +kernel
private theorem indices712 : checkTargetIndices table12 targets712 [] = true := by
  decide +kernel
private theorem accepts712 : LocalRowAccepted (table11.word 712) :=
  acceptLocalRow source712 verified712 indices712

private def targets713 : Array ℕ := #[]
private def witnesses713 : ℕ × ℕ := (0, 0x0)
private theorem source713 : table11.word 713 = 0x608c0424cce5b3 := by decide +kernel
private theorem verified713 : checkLocalExtensions 11 26 0x608c0424cce5b3 targets713 witnesses713 = true := by
  decide +kernel
private theorem indices713 : checkTargetIndices table12 targets713 [] = true := by
  decide +kernel
private theorem accepts713 : LocalRowAccepted (table11.word 713) :=
  acceptLocalRow source713 verified713 indices713

private def targets714 : Array ℕ := #[]
private def witnesses714 : ℕ × ℕ := (0, 0x0)
private theorem source714 : table11.word 714 = 0xd81424cce5b3 := by decide +kernel
private theorem verified714 : checkLocalExtensions 11 26 0xd81424cce5b3 targets714 witnesses714 = true := by
  decide +kernel
private theorem indices714 : checkTargetIndices table12 targets714 [] = true := by
  decide +kernel
private theorem accepts714 : LocalRowAccepted (table11.word 714) :=
  acceptLocalRow source714 verified714 indices714

private def targets715 : Array ℕ := #[]
private def witnesses715 : ℕ × ℕ := (0, 0x0)
private theorem source715 : table11.word 715 = 0x3181424cce5b3 := by decide +kernel
private theorem verified715 : checkLocalExtensions 11 26 0x3181424cce5b3 targets715 witnesses715 = true := by
  decide +kernel
private theorem indices715 : checkTargetIndices table12 targets715 [] = true := by
  decide +kernel
private theorem accepts715 : LocalRowAccepted (table11.word 715) :=
  acceptLocalRow source715 verified715 indices715

private def targets716 : Array ℕ := #[]
private def witnesses716 : ℕ × ℕ := (0, 0x0)
private theorem source716 : table11.word 716 = 0x8581424cce5b3 := by decide +kernel
private theorem verified716 : checkLocalExtensions 11 26 0x8581424cce5b3 targets716 witnesses716 = true := by
  decide +kernel
private theorem indices716 : checkTargetIndices table12 targets716 [] = true := by
  decide +kernel
private theorem accepts716 : LocalRowAccepted (table11.word 716) :=
  acceptLocalRow source716 verified716 indices716

private def targets717 : Array ℕ := #[]
private def witnesses717 : ℕ × ℕ := (0, 0x0)
private theorem source717 : table11.word 717 = 0x8981424cce5b3 := by decide +kernel
private theorem verified717 : checkLocalExtensions 11 26 0x8981424cce5b3 targets717 witnesses717 = true := by
  decide +kernel
private theorem indices717 : checkTargetIndices table12 targets717 [] = true := by
  decide +kernel
private theorem accepts717 : LocalRowAccepted (table11.word 717) :=
  acceptLocalRow source717 verified717 indices717

private def targets718 : Array ℕ := #[0x220a44261992365b3, 0x228244261992365b3, 0x120c13221992365b3, 0x120c23221992365b3, 0x128423221992365b3, 0x241423221992365b3, 0x250423221992365b3, 0x1808c426e00cce5b3, 0x180c1226e00cce5b3, 0x23602422632ce5b3, 0x84e02422632ce5b3, 0x301023092632ce5b3, 0x2808c5c0064cce5b3, 0x3108d81424cce5b3, 0x3208d81424cce5b3, 0x4488d81424cce5b3, 0x4c08d81424cce5b3, 0xc088d81424cce5b3, 0xc408d81424cce5b3, 0x12108d81424cce5b3, 0x12208d81424cce5b3, 0x13008d81424cce5b3, 0x20488d81424cce5b3, 0x20c08d81424cce5b3, 0x24088d81424cce5b3, 0x24408d81424cce5b3, 0x2c008d81424cce5b3, 0x30408d81424cce5b3, 0x31008d81424cce5b3]
private def witnesses718 : ℕ × ℕ := (36, 0xba9876543210001c06200000ba9876534210001b06100000ba9876543210001b06080000ba9876543210001a0580000097b8a5243610000c0520000097538b026a4100060510000097548b026a3100060508000097548b326a01000505010000ba9876534210001904900000ba9876543210001904880000ba9876543210001804810000ba9876543210001704180000ba9876534210001604110000ba9876543210001604090000ba9876543210001502600000ba9876543210001402440000ba98765432100013024200008a64b93157020004022400008a64b93257010003022200008a69b70524310008021800008a64b9352701000202060000ba9876534210001201900000ba9876543210001201880000ba98765432100011018100009a78b614352000070124000097a5b820461300010118000097a5b823461000000111000097a5b8243610000001090000ba9876543210001000980000ba9876534210000f00910000ba9876543210000f00890000ba9876543210000e00640000ba9876543210000d006200009875ba462301000b00460000a896b7452301000a00260000a987b654321000090019)
private theorem source718 : table11.word 718 = 0x8d81424cce5b3 := by decide +kernel
private theorem verified718 : checkLocalExtensions 11 26 0x8d81424cce5b3 targets718 witnesses718 = true := by
  decide +kernel
private theorem indices718 : checkTargetIndices table12 targets718 [333, 334, 792, 808, 810, 818, 820, 1241, 1263, 1574, 1580, 1939, 2186, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239] = true := by
  decide +kernel
private theorem accepts718 : LocalRowAccepted (table11.word 718) :=
  acceptLocalRow source718 verified718 indices718

private def targets719 : Array ℕ := #[0x120a49221992365b3, 0x128249221992365b3, 0x128413221992365b3, 0x124423221992365b3, 0x18088c26e00cce5b3, 0x18841226e00cce5b3, 0x32602422632ce5b3, 0x8c602422632ce5b3, 0x301221092632ce5b3, 0x3208d81424cce5b3, 0x4c08d81424cce5b3, 0x13008d81424cce5b3, 0x4c0c981424cce5b3, 0xc08c981424cce5b3, 0xc40c981424cce5b3, 0x1210c981424cce5b3, 0x2048c981424cce5b3, 0x20c0c981424cce5b3, 0x2408c981424cce5b3, 0x2440c981424cce5b3, 0x2808c981424cce5b3, 0x2840c981424cce5b3, 0x2c00c981424cce5b3, 0x3010c981424cce5b3, 0x3040c981424cce5b3]
private def witnesses719 : ℕ × ℕ := (35, 0xba9876534210001806100000ba9876543210001806080000ba9876543210001706020000ba9876543210001605800000ba9876534210001505100000ba9876543210001505080000ba9876543210001405010000ba9876534210001304900000ba9876543210001304880000ba9876543210001204810000ba9876543210001104180000ba9876534210001004110000ba98765432100010040900008a9b76143250000b026000008a9b76143520000b02440000ba9876543210000f024200008a64b93157020002022400008a64b93217050003022200008a69b70154320005021800008a64b9351702000302060000ba9876534210000e01900000ba9876543210000e01880000ba9876543210000d018100009a78b61435200004012400009a75b82046130001011800009a75b82346100000011100009a75b8243610000001090000ba9876543210000c00980000ab8967352401000a00910000ab8967452301000a008900009871ba465302000800640000ab9876243510000900620000ab9876543210000900460000a896b7452301000700260000a987b654321000060019)
private theorem source719 : table11.word 719 = 0xc981424cce5b3 := by decide +kernel
private theorem verified719 : checkLocalExtensions 11 26 0xc981424cce5b3 targets719 witnesses719 = true := by
  decide +kernel
private theorem indices719 : checkTargetIndices table12 targets719 [766, 767, 793, 809, 1234, 1264, 1575, 1581, 1960, 2225, 2227, 2232, 2240, 2241, 2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252] = true := by
  decide +kernel
private theorem accepts719 : LocalRowAccepted (table11.word 719) :=
  acceptLocalRow source719 verified719 indices719

theorem localBlock59 (i : ℕ) (hi : 708 ≤ i ∧ i < 720) :
    LocalRowAccepted (table11.word i) := by
  by_cases h708 : i = 708
  · rw [h708]; exact accepts708
  by_cases h709 : i = 709
  · rw [h709]; exact accepts709
  by_cases h710 : i = 710
  · rw [h710]; exact accepts710
  by_cases h711 : i = 711
  · rw [h711]; exact accepts711
  by_cases h712 : i = 712
  · rw [h712]; exact accepts712
  by_cases h713 : i = 713
  · rw [h713]; exact accepts713
  by_cases h714 : i = 714
  · rw [h714]; exact accepts714
  by_cases h715 : i = 715
  · rw [h715]; exact accepts715
  by_cases h716 : i = 716
  · rw [h716]; exact accepts716
  by_cases h717 : i = 717
  · rw [h717]; exact accepts717
  by_cases h718 : i = 718
  · rw [h718]; exact accepts718
  rw [show i = 719 by omega]; exact accepts719
end Erdos23Residual25D12
