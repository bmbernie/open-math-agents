import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets612 : Array ℕ := #[]
private def witnesses612 : ℕ × ℕ := (0, 0x0)
private theorem source612 : table11.word 612 = 0x202c02632ce5b3 := by decide +kernel
private theorem verified612 : checkLocalExtensions 11 26 0x202c02632ce5b3 targets612 witnesses612 = true := by
  decide +kernel
private theorem indices612 : checkTargetIndices table12 targets612 [] = true := by
  decide +kernel
private theorem accepts612 : LocalRowAccepted (table11.word 612) :=
  acceptLocalRow source612 verified612 indices612

private def targets613 : Array ℕ := #[]
private def witnesses613 : ℕ × ℕ := (0, 0x0)
private theorem source613 : table11.word 613 = 0x280c02632ce5b3 := by decide +kernel
private theorem verified613 : checkLocalExtensions 11 26 0x280c02632ce5b3 targets613 witnesses613 = true := by
  decide +kernel
private theorem indices613 : checkTargetIndices table12 targets613 [] = true := by
  decide +kernel
private theorem accepts613 : LocalRowAccepted (table11.word 613) :=
  acceptLocalRow source613 verified613 indices613

private def targets614 : Array ℕ := #[]
private def witnesses614 : ℕ × ℕ := (0, 0x0)
private theorem source614 : table11.word 614 = 0x402c02632ce5b3 := by decide +kernel
private theorem verified614 : checkLocalExtensions 11 26 0x402c02632ce5b3 targets614 witnesses614 = true := by
  decide +kernel
private theorem indices614 : checkTargetIndices table12 targets614 [] = true := by
  decide +kernel
private theorem accepts614 : LocalRowAccepted (table11.word 614) :=
  acceptLocalRow source614 verified614 indices614

private def targets615 : Array ℕ := #[]
private def witnesses615 : ℕ × ℕ := (0, 0x0)
private theorem source615 : table11.word 615 = 0x404c02632ce5b3 := by decide +kernel
private theorem verified615 : checkLocalExtensions 11 26 0x404c02632ce5b3 targets615 witnesses615 = true := by
  decide +kernel
private theorem indices615 : checkTargetIndices table12 targets615 [] = true := by
  decide +kernel
private theorem accepts615 : LocalRowAccepted (table11.word 615) :=
  acceptLocalRow source615 verified615 indices615

private def targets616 : Array ℕ := #[]
private def witnesses616 : ℕ × ℕ := (0, 0x0)
private theorem source616 : table11.word 616 = 0x600c02632ce5b3 := by decide +kernel
private theorem verified616 : checkLocalExtensions 11 26 0x600c02632ce5b3 targets616 witnesses616 = true := by
  decide +kernel
private theorem indices616 : checkTargetIndices table12 targets616 [] = true := by
  decide +kernel
private theorem accepts616 : LocalRowAccepted (table11.word 616) :=
  acceptLocalRow source616 verified616 indices616

private def targets617 : Array ℕ := #[0x220e40191992365b3, 0x228640191992365b3, 0x320245221992365b3, 0x280c0c19e00cce5b3, 0x38004c26e00cce5b3, 0x300980261932ce5b3, 0x380084262632ce5b3, 0x260602422632ce5b3, 0x300940462632ce5b3, 0x61602c02632ce5b3, 0x84e02c02632ce5b3, 0x8c602c02632ce5b3, 0xe0602c02632ce5b3, 0x180e02c02632ce5b3, 0x184602c02632ce5b3, 0x260602c02632ce5b3]
private def witnesses617 : ℕ × ℕ := (35, 0xba9876543210000f04c000009ab867243150000704a000009ab8675431200007048400009ab8675432100007048200009ab8762431500007046000009ab8765431200007044400009ab8765432100007044200009764ba3158020002042400009764ba325801000204220000976ab80524310004041800009764ba352801000204060000ba9876534210000e03100000ba9876543210000e03080000ba9876543210000d03010000a819b7643520000302240000a829b7643510000302220000a852b9104763000102180000a852b9134760000002110000a852b9143760000002090000a859b7643210000302060000ba9876543210000c01c00000ba9876543210000b01180000ba9876534210000a01110000ba9876543210000a01090000ba9876243150000900e00000ba9876543120000900c40000ba9876543210000900c20000a98b61743520000800a40000a98b62743510000800a20000a98b65743210000800860000a98b71643520000800640000a98b72643510000800620000a98b756432100008004600009a76b8452301000600260000a98b7654321000050019)
private theorem source617 : table11.word 617 = 0x602c02632ce5b3 := by decide +kernel
private theorem verified617 : checkLocalExtensions 11 26 0x602c02632ce5b3 targets617 witnesses617 = true := by
  decide +kernel
private theorem indices617 : checkTargetIndices table12 targets617 [261, 262, 761, 1206, 1228, 1373, 1481, 1590, 1639, 1807, 1808, 1809, 1810, 1811, 1812, 1813] = true := by
  decide +kernel
private theorem accepts617 : LocalRowAccepted (table11.word 617) :=
  acceptLocalRow source617 verified617 indices617

private def targets618 : Array ℕ := #[]
private def witnesses618 : ℕ × ℕ := (0, 0x0)
private theorem source618 : table11.word 618 = 0x2c22632ce5b3 := by decide +kernel
private theorem verified618 : checkLocalExtensions 11 26 0x2c22632ce5b3 targets618 witnesses618 = true := by
  decide +kernel
private theorem indices618 : checkTargetIndices table12 targets618 [] = true := by
  decide +kernel
private theorem accepts618 : LocalRowAccepted (table11.word 618) :=
  acceptLocalRow source618 verified618 indices618

private def targets619 : Array ℕ := #[]
private def witnesses619 : ℕ × ℕ := (0, 0x0)
private theorem source619 : table11.word 619 = 0x4c22632ce5b3 := by decide +kernel
private theorem verified619 : checkLocalExtensions 11 26 0x4c22632ce5b3 targets619 witnesses619 = true := by
  decide +kernel
private theorem indices619 : checkTargetIndices table12 targets619 [] = true := by
  decide +kernel
private theorem accepts619 : LocalRowAccepted (table11.word 619) :=
  acceptLocalRow source619 verified619 indices619

private def targets620 : Array ℕ := #[]
private def witnesses620 : ℕ × ℕ := (0, 0x0)
private theorem source620 : table11.word 620 = 0x8c22632ce5b3 := by decide +kernel
private theorem verified620 : checkLocalExtensions 11 26 0x8c22632ce5b3 targets620 witnesses620 = true := by
  decide +kernel
private theorem indices620 : checkTargetIndices table12 targets620 [] = true := by
  decide +kernel
private theorem accepts620 : LocalRowAccepted (table11.word 620) :=
  acceptLocalRow source620 verified620 indices620

private def targets621 : Array ℕ := #[0x18104c191992365b3, 0x300a45221992365b3, 0x12104c19e00cce5b3, 0x13004c19e00cce5b3, 0x61680062632ce5b3, 0x61602422632ce5b3, 0x61700422632ce5b3, 0x38000cc22632ce5b3]
private def witnesses621 : ℕ × ℕ := (16, 0xba98765432100007070000008ba9527436100006062000008ba9527306140005061000008ba9527406130005060800008ba9527436100005060100009ba8675432100004058000009ba8765432100004054000009763ab0528410001051000009764ab0528310001050800009764ab352801000105010000895ab2143760000304c00000986ba7543210000204a00000987ba65432100002046000009876ba5042130000041800009876ba5342100000041100009876ba54321000000409)
private theorem source621 : table11.word 621 = 0xcc22632ce5b3 := by decide +kernel
private theorem verified621 : checkLocalExtensions 11 26 0xcc22632ce5b3 targets621 witnesses621 = true := by
  decide +kernel
private theorem indices621 : checkTargetIndices table12 targets621 [171, 758, 1176, 1177, 1457, 1578, 1595, 1814] = true := by
  decide +kernel
private theorem accepts621 : LocalRowAccepted (table11.word 621) :=
  acceptLocalRow source621 verified621 indices621

private def targets622 : Array ℕ := #[0x18104c191992365b3, 0x19004c191992365b3, 0x112244191992365b3, 0x30084c26e00cce5b3, 0x61680092632ce5b3, 0x380012c22632ce5b3]
private def witnesses622 : ℕ × ℕ := (17, 0xba98765432100005070000008ba925743610000406200000852ba94763010003061000008ba9527436100004060400009ba8675432100004058000009ba876543210000405400000976ba84523010003051000008952ab143760000104c000009862ab143750000204a000009865ab1437200002048400008952ab6437100000048200009872ab1436500002046000009875ab1436200002044400008952ab7436100000044200009876ab1435200001042400009876ab2435100000042200009876ab54321000000406)
private theorem source622 : table11.word 622 = 0x12c22632ce5b3 := by decide +kernel
private theorem verified622 : checkLocalExtensions 11 26 0x12c22632ce5b3 targets622 witnesses622 = true := by
  decide +kernel
private theorem indices622 : checkTargetIndices table12 targets622 [171, 172, 229, 1226, 1470, 1815] = true := by
  decide +kernel
private theorem accepts622 : LocalRowAccepted (table11.word 622) :=
  acceptLocalRow source622 verified622 indices622

private def targets623 : Array ℕ := #[0x19004c191992365b3, 0x308245221992365b3, 0x13004c19e00cce5b3, 0x13040c19e00cce5b3, 0x70680062632ce5b3, 0x61602c02632ce5b3, 0x380048c22632ce5b3]
private def witnesses623 : ℕ × ℕ := (15, 0xba98765432100006070000008ba9527306140005061000008ba9527406130005060800008ba9527436100005060100009ba8671435200004058000009ba8761435200004054000009763ab0158420001051000009764ab0158320001050800009764ab315802000105010000981ba7643520000304c00000986ba7143520000204820000987ba61435200002044200009876ba1045230000041800009876ba1345200000041100009876ba14352000000409)
private theorem source623 : table11.word 623 = 0x48c22632ce5b3 := by decide +kernel
private theorem verified623 : checkLocalExtensions 11 26 0x48c22632ce5b3 targets623 witnesses623 = true := by
  decide +kernel
private theorem indices623 : checkTargetIndices table12 targets623 [172, 760, 1177, 1200, 1458, 1807, 1816] = true := by
  decide +kernel
private theorem accepts623 : LocalRowAccepted (table11.word 623) :=
  acceptLocalRow source623 verified623 indices623

theorem localBlock51 (i : ℕ) (hi : 612 ≤ i ∧ i < 624) :
    LocalRowAccepted (table11.word i) := by
  by_cases h612 : i = 612
  · rw [h612]; exact accepts612
  by_cases h613 : i = 613
  · rw [h613]; exact accepts613
  by_cases h614 : i = 614
  · rw [h614]; exact accepts614
  by_cases h615 : i = 615
  · rw [h615]; exact accepts615
  by_cases h616 : i = 616
  · rw [h616]; exact accepts616
  by_cases h617 : i = 617
  · rw [h617]; exact accepts617
  by_cases h618 : i = 618
  · rw [h618]; exact accepts618
  by_cases h619 : i = 619
  · rw [h619]; exact accepts619
  by_cases h620 : i = 620
  · rw [h620]; exact accepts620
  by_cases h621 : i = 621
  · rw [h621]; exact accepts621
  by_cases h622 : i = 622
  · rw [h622]; exact accepts622
  rw [show i = 623 by omega]; exact accepts623
end Erdos23Residual25D12
