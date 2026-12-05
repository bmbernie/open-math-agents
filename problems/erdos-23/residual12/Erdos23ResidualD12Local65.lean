import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets768 : Array ℕ := #[]
private def witnesses768 : ℕ × ℕ := (0, 0x0)
private theorem source768 : table11.word 768 = 0x10260464cce5b3 := by decide +kernel
private theorem verified768 : checkLocalExtensions 11 26 0x10260464cce5b3 targets768 witnesses768 = true := by
  decide +kernel
private theorem indices768 : checkTargetIndices table12 targets768 [] = true := by
  decide +kernel
private theorem accepts768 : LocalRowAccepted (table11.word 768) :=
  acceptLocalRow source768 verified768 indices768

private def targets769 : Array ℕ := #[]
private def witnesses769 : ℕ × ℕ := (0, 0x0)
private theorem source769 : table11.word 769 = 0x18060464cce5b3 := by decide +kernel
private theorem verified769 : checkLocalExtensions 11 26 0x18060464cce5b3 targets769 witnesses769 = true := by
  decide +kernel
private theorem indices769 : checkTargetIndices table12 targets769 [] = true := by
  decide +kernel
private theorem accepts769 : LocalRowAccepted (table11.word 769) :=
  acceptLocalRow source769 verified769 indices769

private def targets770 : Array ℕ := #[]
private def witnesses770 : ℕ × ℕ := (0, 0x0)
private theorem source770 : table11.word 770 = 0x30060464cce5b3 := by decide +kernel
private theorem verified770 : checkLocalExtensions 11 26 0x30060464cce5b3 targets770 witnesses770 = true := by
  decide +kernel
private theorem indices770 : checkTargetIndices table12 targets770 [] = true := by
  decide +kernel
private theorem accepts770 : LocalRowAccepted (table11.word 770) :=
  acceptLocalRow source770 verified770 indices770

private def targets771 : Array ℕ := #[]
private def witnesses771 : ℕ × ℕ := (0, 0x0)
private theorem source771 : table11.word 771 = 0x40260464cce5b3 := by decide +kernel
private theorem verified771 : checkLocalExtensions 11 26 0x40260464cce5b3 targets771 witnesses771 = true := by
  decide +kernel
private theorem indices771 : checkTargetIndices table12 targets771 [] = true := by
  decide +kernel
private theorem accepts771 : LocalRowAccepted (table11.word 771) :=
  acceptLocalRow source771 verified771 indices771

private def targets772 : Array ℕ := #[]
private def witnesses772 : ℕ × ℕ := (0, 0x0)
private theorem source772 : table11.word 772 = 0x40460464cce5b3 := by decide +kernel
private theorem verified772 : checkLocalExtensions 11 26 0x40460464cce5b3 targets772 witnesses772 = true := by
  decide +kernel
private theorem indices772 : checkTargetIndices table12 targets772 [] = true := by
  decide +kernel
private theorem accepts772 : LocalRowAccepted (table11.word 772) :=
  acceptLocalRow source772 verified772 indices772

private def targets773 : Array ℕ := #[]
private def witnesses773 : ℕ × ℕ := (0, 0x0)
private theorem source773 : table11.word 773 = 0x50060464cce5b3 := by decide +kernel
private theorem verified773 : checkLocalExtensions 11 26 0x50060464cce5b3 targets773 witnesses773 = true := by
  decide +kernel
private theorem indices773 : checkTargetIndices table12 targets773 [] = true := by
  decide +kernel
private theorem accepts773 : LocalRowAccepted (table11.word 773) :=
  acceptLocalRow source773 verified773 indices773

private def targets774 : Array ℕ := #[0x320249221992365b3, 0x38008c26e00cce5b3, 0x3800c0462632ce5b3, 0x320221092632ce5b3, 0x2c00c981424cce5b3, 0x23070006464cce5b3, 0x23070009464cce5b3, 0x23070022464cce5b3, 0x3170060464cce5b3, 0x44f0060464cce5b3, 0xc0f0060464cce5b3, 0x1c070060464cce5b3, 0x23070060464cce5b3]
private def witnesses774 : ℕ × ℕ := (34, 0xba9876543210000c046000009ab7856431200007044400009ab7856432100007044200009ab8765431200007042400009ab8765432100007042200009ab8765042130006041800009ab8765342100006041100009ab8765432100006040900009ab876543210000504060000ba9876543210000b03800000a7b985230164000403100000a7b985240163000403080000a7b985243160000403010000a8b976230154000402900000a8b976240153000402880000a8b976243150000402810000a872b9104653000002180000a872b9134650000002110000a872b9143650000002090000a879b6543210000102060000ba9876530214000a01900000ba9876540213000a01880000ba9876543210000a01810000ba9785604213000901180000ba9785634210000901110000ba9785643210000901090000ba9876504213000900980000ba9876534210000900910000ba9876543210000900890000ba9876543120000800640000ba9876543210000800620000a975b8462301000300460000a986b7452301000300260000a987b654321000020019)
private theorem source774 : table11.word 774 = 0x70060464cce5b3 := by decide +kernel
private theorem verified774 : checkLocalExtensions 11 26 0x70060464cce5b3 targets774 witnesses774 = true := by
  decide +kernel
private theorem indices774 : checkTargetIndices table12 targets774 [772, 1237, 1605, 1961, 2250, 2274, 2284, 2295, 2296, 2297, 2298, 2299, 2300] = true := by
  decide +kernel
private theorem accepts774 : LocalRowAccepted (table11.word 774) :=
  acceptLocalRow source774 verified774 indices774

private def targets775 : Array ℕ := #[]
private def witnesses775 : ℕ × ℕ := (0, 0x0)
private theorem source775 : table11.word 775 = 0x262464cce5b3 := by decide +kernel
private theorem verified775 : checkLocalExtensions 11 26 0x262464cce5b3 targets775 witnesses775 = true := by
  decide +kernel
private theorem indices775 : checkTargetIndices table12 targets775 [] = true := by
  decide +kernel
private theorem accepts775 : LocalRowAccepted (table11.word 775) :=
  acceptLocalRow source775 verified775 indices775

private def targets776 : Array ℕ := #[]
private def witnesses776 : ℕ × ℕ := (0, 0x0)
private theorem source776 : table11.word 776 = 0x462464cce5b3 := by decide +kernel
private theorem verified776 : checkLocalExtensions 11 26 0x462464cce5b3 targets776 witnesses776 = true := by
  decide +kernel
private theorem indices776 : checkTargetIndices table12 targets776 [] = true := by
  decide +kernel
private theorem accepts776 : LocalRowAccepted (table11.word 776) :=
  acceptLocalRow source776 verified776 indices776

private def targets777 : Array ℕ := #[]
private def witnesses777 : ℕ × ℕ := (0, 0x0)
private theorem source777 : table11.word 777 = 0x862464cce5b3 := by decide +kernel
private theorem verified777 : checkLocalExtensions 11 26 0x862464cce5b3 targets777 witnesses777 = true := by
  decide +kernel
private theorem indices777 : checkTargetIndices table12 targets777 [] = true := by
  decide +kernel
private theorem accepts777 : LocalRowAccepted (table11.word 777) :=
  acceptLocalRow source777 verified777 indices777

private def targets778 : Array ℕ := #[0x9120c261992365b3, 0x108c13221992365b3, 0x3108c26e00cce5b3, 0x3108dc0064cce5b3, 0x3108d81424cce5b3, 0x3170006464cce5b3, 0x3170022464cce5b3]
private def witnesses778 : ℕ × ℕ := (18, 0x7ba9852436100006070000008ba97624351000060680000087ba9263051400040610000087ba9264051300040608000087ba926435100004060100009ba87654321000050580000097ba856432100003052000009753ab0628410001051000009754ab0628310001050800009754ab36280100010501000098ba76543210000304c000009863ab0527410001049000009864ab0527310001048800009864ab352701000104810000987ba65432100002046000009876ba5042130000041800009876ba5342100000041100009876ba54321000000409)
private theorem source778 : table11.word 778 = 0xc62464cce5b3 := by decide +kernel
private theorem verified778 : checkLocalExtensions 11 26 0xc62464cce5b3 targets778 witnesses778 = true := by
  decide +kernel
private theorem indices778 : checkTargetIndices table12 targets778 [305, 791, 1229, 2166, 2224, 2267, 2285] = true := by
  decide +kernel
private theorem accepts778 : LocalRowAccepted (table11.word 778) :=
  acceptLocalRow source778 verified778 indices778

private def targets779 : Array ℕ := #[0x9120c261992365b3, 0x92244261992365b3, 0x108c1226e00cce5b3, 0x48913c0064cce5b3, 0x3170009464cce5b3]
private def witnesses779 : ℕ × ℕ := (15, 0x7ba9852436100004070000008ba976243510000406800000872ba946530100020610000087ba294653010003060400009ba87654321000040580000097ba58462301000305200000975ba846230100020510000098ba67452301000304c00000986ba74523010002049000008792ab1436500001046000009785ab1436200001044400007985ab2436100000044200009876ab1435200001042400008976ab2435100000042200009876ab54321000000406)
private theorem source779 : table11.word 779 = 0x1262464cce5b3 := by decide +kernel
private theorem verified779 : checkLocalExtensions 11 26 0x1262464cce5b3 targets779 witnesses779 = true := by
  decide +kernel
private theorem indices779 : checkTargetIndices table12 targets779 [305, 320, 1261, 2190, 2275] = true := by
  decide +kernel
private theorem accepts779 : LocalRowAccepted (table11.word 779) :=
  acceptLocalRow source779 verified779 indices779

theorem localBlock64 (i : ℕ) (hi : 768 ≤ i ∧ i < 780) :
    LocalRowAccepted (table11.word i) := by
  by_cases h768 : i = 768
  · rw [h768]; exact accepts768
  by_cases h769 : i = 769
  · rw [h769]; exact accepts769
  by_cases h770 : i = 770
  · rw [h770]; exact accepts770
  by_cases h771 : i = 771
  · rw [h771]; exact accepts771
  by_cases h772 : i = 772
  · rw [h772]; exact accepts772
  by_cases h773 : i = 773
  · rw [h773]; exact accepts773
  by_cases h774 : i = 774
  · rw [h774]; exact accepts774
  by_cases h775 : i = 775
  · rw [h775]; exact accepts775
  by_cases h776 : i = 776
  · rw [h776]; exact accepts776
  by_cases h777 : i = 777
  · rw [h777]; exact accepts777
  by_cases h778 : i = 778
  · rw [h778]; exact accepts778
  rw [show i = 779 by omega]; exact accepts779
end Erdos23Residual25D12
