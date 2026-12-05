import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets828 : Array ℕ := #[]
private def witnesses828 : ℕ × ℕ := (0, 0x0)
private theorem source828 : table11.word 828 = 0x600c0464cce5b3 := by decide +kernel
private theorem verified828 : checkLocalExtensions 11 26 0x600c0464cce5b3 targets828 witnesses828 = true := by
  decide +kernel
private theorem indices828 : checkTargetIndices table12 targets828 [] = true := by
  decide +kernel
private theorem accepts828 : LocalRowAccepted (table11.word 828) :=
  acceptLocalRow source828 verified828 indices828

private def targets829 : Array ℕ := #[0x310280462632ce5b3, 0x308281092632ce5b3, 0x31008dc0064cce5b3, 0x3020c5c0064cce5b3, 0x308113c0064cce5b3, 0x29018062464cce5b3, 0x26064081464cce5b3, 0x29018089464cce5b3, 0xc0e40c0464cce5b3, 0x190640c0464cce5b3]
private def witnesses829 : ℕ × ℕ := (34, 0xb9a785643210000904c000009ab8765302140006049000009ab8765402130006048800009ab87654321000060481000097ab8514362000030444000097ab8524361000030442000097ab5806243100040418000097ab5836240100040411000097ab5846230100040409000097ab85643210000204060000ba9876543210000903200000a9b785630214000603100000a9b785640213000603080000a9b785643210000603010000a89b76143520000302240000a89b76243510000302220000a89b67052431000402180000a89b67352401000402110000a89b67452301000402090000a89b76543210000202060000ba9876530214000801900000ba9876540213000801880000ba98765432100008018100009ab7856042130007011800009ab7856342100007011100009ab785643210000701090000a9b876504213000700980000a9b876534210000700910000a9b876543210000700890000a9b876543120000500640000a9b8765432100005006200009a75b8462301000100460000a986b7452301000100260000a987b654321000000019)
private theorem source829 : table11.word 829 = 0x640c0464cce5b3 := by decide +kernel
private theorem verified829 : checkLocalExtensions 11 26 0x640c0464cce5b3 targets829 witnesses829 = true := by
  decide +kernel
private theorem indices829 : checkTargetIndices table12 targets829 [1734, 1982, 2177, 2189, 2201, 2347, 2410, 2415, 2593, 2594] = true := by
  decide +kernel
private theorem accepts829 : LocalRowAccepted (table11.word 829) :=
  acceptLocalRow source829 verified829 indices829

private def targets830 : Array ℕ := #[]
private def witnesses830 : ℕ × ℕ := (0, 0x0)
private theorem source830 : table11.word 830 = 0x30180464cce5b3 := by decide +kernel
private theorem verified830 : checkLocalExtensions 11 26 0x30180464cce5b3 targets830 witnesses830 = true := by
  decide +kernel
private theorem indices830 : checkTargetIndices table12 targets830 [] = true := by
  decide +kernel
private theorem accepts830 : LocalRowAccepted (table11.word 830) :=
  acceptLocalRow source830 verified830 indices830

private def targets831 : Array ℕ := #[]
private def witnesses831 : ℕ × ℕ := (0, 0x0)
private theorem source831 : table11.word 831 = 0x40380464cce5b3 := by decide +kernel
private theorem verified831 : checkLocalExtensions 11 26 0x40380464cce5b3 targets831 witnesses831 = true := by
  decide +kernel
private theorem indices831 : checkTargetIndices table12 targets831 [] = true := by
  decide +kernel
private theorem accepts831 : LocalRowAccepted (table11.word 831) :=
  acceptLocalRow source831 verified831 indices831

private def targets832 : Array ℕ := #[]
private def witnesses832 : ℕ × ℕ := (0, 0x0)
private theorem source832 : table11.word 832 = 0x40580464cce5b3 := by decide +kernel
private theorem verified832 : checkLocalExtensions 11 26 0x40580464cce5b3 targets832 witnesses832 = true := by
  decide +kernel
private theorem indices832 : checkTargetIndices table12 targets832 [] = true := by
  decide +kernel
private theorem accepts832 : LocalRowAccepted (table11.word 832) :=
  acceptLocalRow source832 verified832 indices832

private def targets833 : Array ℕ := #[]
private def witnesses833 : ℕ × ℕ := (0, 0x0)
private theorem source833 : table11.word 833 = 0x44180464cce5b3 := by decide +kernel
private theorem verified833 : checkLocalExtensions 11 26 0x44180464cce5b3 targets833 witnesses833 = true := by
  decide +kernel
private theorem indices833 : checkTargetIndices table12 targets833 [] = true := by
  decide +kernel
private theorem accepts833 : LocalRowAccepted (table11.word 833) :=
  acceptLocalRow source833 verified833 indices833

private def targets834 : Array ℕ := #[]
private def witnesses834 : ℕ × ℕ := (0, 0x0)
private theorem source834 : table11.word 834 = 0x381464cce5b3 := by decide +kernel
private theorem verified834 : checkLocalExtensions 11 26 0x381464cce5b3 targets834 witnesses834 = true := by
  decide +kernel
private theorem indices834 : checkTargetIndices table12 targets834 [] = true := by
  decide +kernel
private theorem accepts834 : LocalRowAccepted (table11.word 834) :=
  acceptLocalRow source834 verified834 indices834

private def targets835 : Array ℕ := #[]
private def witnesses835 : ℕ × ℕ := (0, 0x0)
private theorem source835 : table11.word 835 = 0x581464cce5b3 := by decide +kernel
private theorem verified835 : checkLocalExtensions 11 26 0x581464cce5b3 targets835 witnesses835 = true := by
  decide +kernel
private theorem indices835 : checkTargetIndices table12 targets835 [] = true := by
  decide +kernel
private theorem accepts835 : LocalRowAccepted (table11.word 835) :=
  acceptLocalRow source835 verified835 indices835

private def targets836 : Array ℕ := #[0x300a0c261992365b3, 0x30820c261992365b3, 0x203413221992365b3, 0x212413221992365b3, 0x30088c26e00cce5b3, 0x24088dc0064cce5b3, 0xc0f0006464cce5b3, 0x30400d81464cce5b3, 0x31000d81464cce5b3]
private def witnesses836 : ℕ × ℕ := (17, 0xba9785643210000806400000ba9876543210000806200000ba9876534210000706100000ba98765432100007060800009ba87654321000060580000097ba856432100005052000009753ab0628410003051000009754ab0628310003050800009754ab36280100020501000098ba76543210000504c000009863ab0527410003049000009864ab0527310003048800009864ab352701000204810000987ba65432100004046000009876ba5042130001041800009876ba5342100000041100009876ba54321000000409)
private theorem source836 : table11.word 836 = 0xd81464cce5b3 := by decide +kernel
private theorem verified836 : checkLocalExtensions 11 26 0xd81464cce5b3 targets836 witnesses836 = true := by
  decide +kernel
private theorem indices836 : checkTargetIndices table12 targets836 [315, 316, 796, 798, 1235, 2173, 2269, 2595, 2596] = true := by
  decide +kernel
private theorem accepts836 : LocalRowAccepted (table11.word 836) :=
  acceptLocalRow source836 verified836 indices836

private def targets837 : Array ℕ := #[]
private def witnesses837 : ℕ × ℕ := (0, 0x0)
private theorem source837 : table11.word 837 = 0x1181464cce5b3 := by decide +kernel
private theorem verified837 : checkLocalExtensions 11 26 0x1181464cce5b3 targets837 witnesses837 = true := by
  decide +kernel
private theorem indices837 : checkTargetIndices table12 targets837 [] = true := by
  decide +kernel
private theorem accepts837 : LocalRowAccepted (table11.word 837) :=
  acceptLocalRow source837 verified837 indices837

private def targets838 : Array ℕ := #[0x300a0c261992365b3, 0x300a44261992365b3, 0x300a49221992365b3, 0x22141226e00cce5b3, 0x221113c0064cce5b3, 0xc0f0009464cce5b3, 0x30101381464cce5b3, 0x30801381464cce5b3, 0x31001381464cce5b3]
private def witnesses838 : ℕ × ℕ := (16, 0xba9785643210000806400000ba9876543210000806200000ba9876543210000706100000ba9876543120000606040000ba98765432100006060200009ba87654321000050580000097ba58462301000405200000975ba846230100030510000098ba67452301000404c00000986ba74523010003049000009872ab1436500002046000009785ab1436200001044400009785ab2436100001044200009876ab1435200001042400009876ab2435100001042200009876ab54321000000406)
private theorem source838 : table11.word 838 = 0x1381464cce5b3 := by decide +kernel
private theorem verified838 : checkLocalExtensions 11 26 0x1381464cce5b3 targets838 witnesses838 = true := by
  decide +kernel
private theorem indices838 : checkTargetIndices table12 targets838 [315, 337, 770, 1267, 2196, 2278, 2597, 2598, 2599] = true := by
  decide +kernel
private theorem accepts838 : LocalRowAccepted (table11.word 838) :=
  acceptLocalRow source838 verified838 indices838

private def targets839 : Array ℕ := #[0x30820c261992365b3, 0x308244261992365b3, 0x308249221992365b3, 0x23041226e00cce5b3, 0x230113c0064cce5b3, 0xc870009464cce5b3, 0x30103181464cce5b3, 0x31003181464cce5b3]
private def witnesses839 : ℕ × ℕ := (15, 0xba9785643210000706400000ba9876543210000706200000ba9876543120000606040000ba98765432100006060200009ba87650421300050580000097ba58062431000405200000975ba806243100030501000098ba67052431000404c00000986ba70524310003048100009872ab1046530002046000009785ab1046230001044400009785ab2046130001044200009876ab1045230001042400009876ab2045130001042200009876ab50421300000406)
private theorem source839 : table11.word 839 = 0x3181464cce5b3 := by decide +kernel
private theorem verified839 : checkLocalExtensions 11 26 0x3181464cce5b3 targets839 witnesses839 = true := by
  decide +kernel
private theorem indices839 : checkTargetIndices table12 targets839 [316, 338, 771, 1268, 2197, 2279, 2600, 2601] = true := by
  decide +kernel
private theorem accepts839 : LocalRowAccepted (table11.word 839) :=
  acceptLocalRow source839 verified839 indices839

theorem localBlock69 (i : ℕ) (hi : 828 ≤ i ∧ i < 840) :
    LocalRowAccepted (table11.word i) := by
  by_cases h828 : i = 828
  · rw [h828]; exact accepts828
  by_cases h829 : i = 829
  · rw [h829]; exact accepts829
  by_cases h830 : i = 830
  · rw [h830]; exact accepts830
  by_cases h831 : i = 831
  · rw [h831]; exact accepts831
  by_cases h832 : i = 832
  · rw [h832]; exact accepts832
  by_cases h833 : i = 833
  · rw [h833]; exact accepts833
  by_cases h834 : i = 834
  · rw [h834]; exact accepts834
  by_cases h835 : i = 835
  · rw [h835]; exact accepts835
  by_cases h836 : i = 836
  · rw [h836]; exact accepts836
  by_cases h837 : i = 837
  · rw [h837]; exact accepts837
  by_cases h838 : i = 838
  · rw [h838]; exact accepts838
  rw [show i = 839 by omega]; exact accepts839
end Erdos23Residual25D12
