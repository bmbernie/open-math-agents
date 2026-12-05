import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets636 : Array ℕ := #[]
private def witnesses636 : ℕ × ℕ := (0, 0x0)
private theorem source636 : table11.word 636 = 0x405012632ce5b3 := by decide +kernel
private theorem verified636 : checkLocalExtensions 11 26 0x405012632ce5b3 targets636 witnesses636 = true := by
  decide +kernel
private theorem indices636 : checkTargetIndices table12 targets636 [] = true := by
  decide +kernel
private theorem accepts636 : LocalRowAccepted (table11.word 636) :=
  acceptLocalRow source636 verified636 indices636

private def targets637 : Array ℕ := #[]
private def witnesses637 : ℕ × ℕ := (0, 0x0)
private theorem source637 : table11.word 637 = 0x411012632ce5b3 := by decide +kernel
private theorem verified637 : checkLocalExtensions 11 26 0x411012632ce5b3 targets637 witnesses637 = true := by
  decide +kernel
private theorem indices637 : checkTargetIndices table12 targets637 [] = true := by
  decide +kernel
private theorem accepts637 : LocalRowAccepted (table11.word 637) :=
  acceptLocalRow source637 verified637 indices637

private def targets638 : Array ℕ := #[]
private def witnesses638 : ℕ × ℕ := (0, 0x0)
private theorem source638 : table11.word 638 = 0x481012632ce5b3 := by decide +kernel
private theorem verified638 : checkLocalExtensions 11 26 0x481012632ce5b3 targets638 witnesses638 = true := by
  decide +kernel
private theorem indices638 : checkTargetIndices table12 targets638 [] = true := by
  decide +kernel
private theorem accepts638 : LocalRowAccepted (table11.word 638) :=
  acceptLocalRow source638 verified638 indices638

private def targets639 : Array ℕ := #[]
private def witnesses639 : ℕ × ℕ := (0, 0x0)
private theorem source639 : table11.word 639 = 0x3092632ce5b3 := by decide +kernel
private theorem verified639 : checkLocalExtensions 11 26 0x3092632ce5b3 targets639 witnesses639 = true := by
  decide +kernel
private theorem indices639 : checkTargetIndices table12 targets639 [] = true := by
  decide +kernel
private theorem accepts639 : LocalRowAccepted (table11.word 639) :=
  acceptLocalRow source639 verified639 indices639

private def targets640 : Array ℕ := #[]
private def witnesses640 : ℕ × ℕ := (0, 0x0)
private theorem source640 : table11.word 640 = 0x5092632ce5b3 := by decide +kernel
private theorem verified640 : checkLocalExtensions 11 26 0x5092632ce5b3 targets640 witnesses640 = true := by
  decide +kernel
private theorem indices640 : checkTargetIndices table12 targets640 [] = true := by
  decide +kernel
private theorem accepts640 : LocalRowAccepted (table11.word 640) :=
  acceptLocalRow source640 verified640 indices640

private def targets641 : Array ℕ := #[0x20484c191992365b3, 0x20884c191992365b3, 0x91244261992365b3, 0x92245221992365b3, 0x20484c19e00cce5b3, 0x204c0c19e00cce5b3, 0x104c1226e00cce5b3, 0x84e80062632ce5b3, 0x30800d092632ce5b3, 0x32000d092632ce5b3]
private def witnesses641 : ℕ × ℕ := (15, 0xba9867543210000906800000ba9876543210000906400000764ba9583210000606200000ba98765432100008061000009ba8675432100007058000009ba8765432100007054000009763ab0528410003051000007694ab0528310002050800007694ab352801000205010000985ba7643210000504c00000986ba7543210000404a00000987ba65432100004046000009876ba5042130001041800009876ba5342100001041100009876ba54321000000409)
private theorem source641 : table11.word 641 = 0xd092632ce5b3 := by decide +kernel
private theorem verified641 : checkLocalExtensions 11 26 0xd092632ce5b3 targets641 witnesses641 = true := by
  decide +kernel
private theorem indices641 : checkTargetIndices table12 targets641 [175, 176, 319, 750, 1181, 1203, 1260, 1459, 1935, 1936] = true := by
  decide +kernel
private theorem accepts641 : LocalRowAccepted (table11.word 641) :=
  acceptLocalRow source641 verified641 indices641

private def targets642 : Array ℕ := #[0x20484c191992365b3, 0x204a44191992365b3, 0x204e40191992365b3, 0x104c13221992365b3, 0x2304c26e00cce5b3, 0x84e80092632ce5b3, 0x308013092632ce5b3, 0x320013092632ce5b3]
private def witnesses642 : ℕ × ℕ := (19, 0xba9867543210000706800000ba98765432100007064000007642ab183950000306200000ba98765432100006061000007645ab1839200003060400007645ab2839100003060200009ba8675432100005058000009ba876543210000505400000976ba84523010004051000009852ab143760000204c000009862ab143750000104a000009865ab1437200001048400009865ab2437100001048200009872ab1436500001046000009875ab1436200001044400009875ab2436100001044200009876ab1435200000042400009876ab2435100000042200009876ab54321000000406)
private theorem source642 : table11.word 642 = 0x13092632ce5b3 := by decide +kernel
private theorem verified642 : checkLocalExtensions 11 26 0x13092632ce5b3 targets642 witnesses642 = true := by
  decide +kernel
private theorem indices642 : checkTargetIndices table12 targets642 [175, 233, 259, 790, 1219, 1471, 1937, 1938] = true := by
  decide +kernel
private theorem accepts642 : LocalRowAccepted (table11.word 642) :=
  acceptLocalRow source642 verified642 indices642

private def targets643 : Array ℕ := #[]
private def witnesses643 : ℕ × ℕ := (0, 0x0)
private theorem source643 : table11.word 643 = 0x21092632ce5b3 := by decide +kernel
private theorem verified643 : checkLocalExtensions 11 26 0x21092632ce5b3 targets643 witnesses643 = true := by
  decide +kernel
private theorem indices643 : checkTargetIndices table12 targets643 [] = true := by
  decide +kernel
private theorem accepts643 : LocalRowAccepted (table11.word 643) :=
  acceptLocalRow source643 verified643 indices643

private def targets644 : Array ℕ := #[0x20884c191992365b3, 0x208a44191992365b3, 0x208e40191992365b3, 0x3104c26e00cce5b3, 0x88e80092632ce5b3, 0x301023092632ce5b3, 0x320023092632ce5b3]
private def witnesses644 : ℕ × ℕ := (18, 0xba9867543210000606800000ba9876543210000606400000ba9876243150000506200000ba9876543120000506040000ba98765432100005060200009ba8675342100004058000009ba876534210000405400000976ba83524010003050800009852ab134760000204c000009862ab134750000104a000009865ab1347200001048400009865ab2347100001048200009872ab1346500001046000009875ab1346200001044400009875ab2346100001044200009876ab1345200000042400009876ab2345100000042200009876ab53421000000406)
private theorem source644 : table11.word 644 = 0x23092632ce5b3 := by decide +kernel
private theorem verified644 : checkLocalExtensions 11 26 0x23092632ce5b3 targets644 witnesses644 = true := by
  decide +kernel
private theorem indices644 : checkTargetIndices table12 targets644 [176, 234, 260, 1220, 1472, 1939, 1940] = true := by
  decide +kernel
private theorem accepts644 : LocalRowAccepted (table11.word 644) :=
  acceptLocalRow source644 verified644 indices644

private def targets645 : Array ℕ := #[]
private def witnesses645 : ℕ × ℕ := (0, 0x0)
private theorem source645 : table11.word 645 = 0x81092632ce5b3 := by decide +kernel
private theorem verified645 : checkLocalExtensions 11 26 0x81092632ce5b3 targets645 witnesses645 = true := by
  decide +kernel
private theorem indices645 : checkTargetIndices table12 targets645 [] = true := by
  decide +kernel
private theorem accepts645 : LocalRowAccepted (table11.word 645) :=
  acceptLocalRow source645 verified645 indices645

private def targets646 : Array ℕ := #[0x204a44191992365b3, 0x208a44191992365b3, 0x20484c19e00cce5b3, 0x204c4419e00cce5b3, 0x84e02422632ce5b3, 0x8c602422632ce5b3, 0x84f00422632ce5b3, 0x302085092632ce5b3, 0x308085092632ce5b3, 0x340085092632ce5b3]
private def witnesses646 : ℕ × ℕ := (14, 0xba9876543210000906800000ba9876243510000706200000ba9876543210000806100000ba98765432100007060400009ba8765432100006058000009ba8765302140005051000009ba8765402130004050800009ba876543210000405010000982ba7543610000304a00000985ba7243610000304840000987ab61435200002042400009875ba2046130001041800009875ba2346100001041100009875ba24361000000409)
private theorem source646 : table11.word 646 = 0x85092632ce5b3 := by decide +kernel
private theorem verified646 : checkLocalExtensions 11 26 0x85092632ce5b3 targets646 witnesses646 = true := by
  decide +kernel
private theorem indices646 : checkTargetIndices table12 targets646 [233, 234, 1181, 1210, 1580, 1581, 1597, 1941, 1942, 1943] = true := by
  decide +kernel
private theorem accepts646 : LocalRowAccepted (table11.word 646) :=
  acceptLocalRow source646 verified646 indices646

private def targets647 : Array ℕ := #[0x204e40191992365b3, 0x208e40191992365b3, 0x204c0c19e00cce5b3, 0x84e02c02632ce5b3, 0x8c602c02632ce5b3, 0x301181092632ce5b3, 0x308181092632ce5b3]
private def witnesses647 : ℕ × ℕ := (13, 0xba9876243150000506200000ba9876543210000606100000ba9876543120000506040000ba98765432100005060200009ba8765302140004051000009ba8765402130003050800009ba876543210000305010000981ab7643520000204240000982ab76435100002042200009852ba1047630001041800009852ba1347600001041100009852ba143760000004090000985ab764321000020406)
private theorem source647 : table11.word 647 = 0x181092632ce5b3 := by decide +kernel
private theorem verified647 : checkLocalExtensions 11 26 0x181092632ce5b3 targets647 witnesses647 = true := by
  decide +kernel
private theorem indices647 : checkTargetIndices table12 targets647 [259, 260, 1203, 1808, 1809, 1944, 1945] = true := by
  decide +kernel
private theorem accepts647 : LocalRowAccepted (table11.word 647) :=
  acceptLocalRow source647 verified647 indices647

theorem localBlock53 (i : ℕ) (hi : 636 ≤ i ∧ i < 648) :
    LocalRowAccepted (table11.word i) := by
  by_cases h636 : i = 636
  · rw [h636]; exact accepts636
  by_cases h637 : i = 637
  · rw [h637]; exact accepts637
  by_cases h638 : i = 638
  · rw [h638]; exact accepts638
  by_cases h639 : i = 639
  · rw [h639]; exact accepts639
  by_cases h640 : i = 640
  · rw [h640]; exact accepts640
  by_cases h641 : i = 641
  · rw [h641]; exact accepts641
  by_cases h642 : i = 642
  · rw [h642]; exact accepts642
  by_cases h643 : i = 643
  · rw [h643]; exact accepts643
  by_cases h644 : i = 644
  · rw [h644]; exact accepts644
  by_cases h645 : i = 645
  · rw [h645]; exact accepts645
  by_cases h646 : i = 646
  · rw [h646]; exact accepts646
  rw [show i = 647 by omega]; exact accepts647
end Erdos23Residual25D12
