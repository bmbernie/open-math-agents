import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets576 : Array ℕ := #[]
private def witnesses576 : ℕ × ℕ := (0, 0x0)
private theorem source576 : table11.word 576 = 0x104422632ce5b3 := by decide +kernel
private theorem verified576 : checkLocalExtensions 11 26 0x104422632ce5b3 targets576 witnesses576 = true := by
  decide +kernel
private theorem indices576 : checkTargetIndices table12 targets576 [] = true := by
  decide +kernel
private theorem accepts576 : LocalRowAccepted (table11.word 576) :=
  acceptLocalRow source576 verified576 indices576

private def targets577 : Array ℕ := #[]
private def witnesses577 : ℕ × ℕ := (0, 0x0)
private theorem source577 : table11.word 577 = 0x108422632ce5b3 := by decide +kernel
private theorem verified577 : checkLocalExtensions 11 26 0x108422632ce5b3 targets577 witnesses577 = true := by
  decide +kernel
private theorem indices577 : checkTargetIndices table12 targets577 [] = true := by
  decide +kernel
private theorem accepts577 : LocalRowAccepted (table11.word 577) :=
  acceptLocalRow source577 verified577 indices577

private def targets578 : Array ℕ := #[]
private def witnesses578 : ℕ × ℕ := (0, 0x0)
private theorem source578 : table11.word 578 = 0x180422632ce5b3 := by decide +kernel
private theorem verified578 : checkLocalExtensions 11 26 0x180422632ce5b3 targets578 witnesses578 = true := by
  decide +kernel
private theorem indices578 : checkTargetIndices table12 targets578 [] = true := by
  decide +kernel
private theorem accepts578 : LocalRowAccepted (table11.word 578) :=
  acceptLocalRow source578 verified578 indices578

private def targets579 : Array ℕ := #[]
private def witnesses579 : ℕ × ℕ := (0, 0x0)
private theorem source579 : table11.word 579 = 0x202422632ce5b3 := by decide +kernel
private theorem verified579 : checkLocalExtensions 11 26 0x202422632ce5b3 targets579 witnesses579 = true := by
  decide +kernel
private theorem indices579 : checkTargetIndices table12 targets579 [] = true := by
  decide +kernel
private theorem accepts579 : LocalRowAccepted (table11.word 579) :=
  acceptLocalRow source579 verified579 indices579

private def targets580 : Array ℕ := #[]
private def witnesses580 : ℕ × ℕ := (0, 0x0)
private theorem source580 : table11.word 580 = 0x280422632ce5b3 := by decide +kernel
private theorem verified580 : checkLocalExtensions 11 26 0x280422632ce5b3 targets580 witnesses580 = true := by
  decide +kernel
private theorem indices580 : checkTargetIndices table12 targets580 [] = true := by
  decide +kernel
private theorem accepts580 : LocalRowAccepted (table11.word 580) :=
  acceptLocalRow source580 verified580 indices580

private def targets581 : Array ℕ := #[]
private def witnesses581 : ℕ × ℕ := (0, 0x0)
private theorem source581 : table11.word 581 = 0x300422632ce5b3 := by decide +kernel
private theorem verified581 : checkLocalExtensions 11 26 0x300422632ce5b3 targets581 witnesses581 = true := by
  decide +kernel
private theorem indices581 : checkTargetIndices table12 targets581 [] = true := by
  decide +kernel
private theorem accepts581 : LocalRowAccepted (table11.word 581) :=
  acceptLocalRow source581 verified581 indices581

private def targets582 : Array ℕ := #[]
private def witnesses582 : ℕ × ℕ := (0, 0x0)
private theorem source582 : table11.word 582 = 0x402422632ce5b3 := by decide +kernel
private theorem verified582 : checkLocalExtensions 11 26 0x402422632ce5b3 targets582 witnesses582 = true := by
  decide +kernel
private theorem indices582 : checkTargetIndices table12 targets582 [] = true := by
  decide +kernel
private theorem accepts582 : LocalRowAccepted (table11.word 582) :=
  acceptLocalRow source582 verified582 indices582

private def targets583 : Array ℕ := #[]
private def witnesses583 : ℕ × ℕ := (0, 0x0)
private theorem source583 : table11.word 583 = 0x408422632ce5b3 := by decide +kernel
private theorem verified583 : checkLocalExtensions 11 26 0x408422632ce5b3 targets583 witnesses583 = true := by
  decide +kernel
private theorem indices583 : checkTargetIndices table12 targets583 [] = true := by
  decide +kernel
private theorem accepts583 : LocalRowAccepted (table11.word 583) :=
  acceptLocalRow source583 verified583 indices583

private def targets584 : Array ℕ := #[]
private def witnesses584 : ℕ × ℕ := (0, 0x0)
private theorem source584 : table11.word 584 = 0x500422632ce5b3 := by decide +kernel
private theorem verified584 : checkLocalExtensions 11 26 0x500422632ce5b3 targets584 witnesses584 = true := by
  decide +kernel
private theorem indices584 : checkTargetIndices table12 targets584 [] = true := by
  decide +kernel
private theorem accepts584 : LocalRowAccepted (table11.word 584) :=
  acceptLocalRow source584 verified584 indices584

private def targets585 : Array ℕ := #[]
private def witnesses585 : ℕ × ℕ := (0, 0x0)
private theorem source585 : table11.word 585 = 0x600422632ce5b3 := by decide +kernel
private theorem verified585 : checkLocalExtensions 11 26 0x600422632ce5b3 targets585 witnesses585 = true := by
  decide +kernel
private theorem indices585 : checkTargetIndices table12 targets585 [] = true := by
  decide +kernel
private theorem accepts585 : LocalRowAccepted (table11.word 585) :=
  acceptLocalRow source585 verified585 indices585

private def targets586 : Array ℕ := #[0x220a44191992365b3, 0x228244191992365b3, 0x120a45221992365b3, 0x128245221992365b3, 0x28084c19e00cce5b3, 0x240c4419e00cce5b3, 0x18084c26e00cce5b3, 0x300884261932ce5b3, 0x280884262632ce5b3, 0x23602422632ce5b3, 0x32602422632ce5b3, 0x43602422632ce5b3, 0x52602422632ce5b3, 0x61602422632ce5b3, 0x62602422632ce5b3, 0x84e02422632ce5b3, 0x8c602422632ce5b3, 0xe0602422632ce5b3, 0x180e02422632ce5b3, 0x184602422632ce5b3, 0x1c0602422632ce5b3, 0x221602422632ce5b3, 0x222602422632ce5b3, 0x241602422632ce5b3, 0x242602422632ce5b3, 0x260602422632ce5b3]
private def witnesses586 : ℕ × ℕ := (36, 0xba9876543210001904c00000ba9876243510001804a00000ba9876543210001804840000ba9876543210001704820000ba9876243510001604600000ba9876543210001604440000ba98765432100015044200009764ba3158020003042400009764ba325801000204220000976ab80524310006041800009764ba352801000204060000ba9876543210001403800000ba9876534210001303100000ba9876543210001303080000ba9876543210001203010000a82b97543610000502a00000a85b97243610000502840000a879b6143520000402240000a875b9204613000102180000a875b9234610000002110000a875b9243610000002090000ba9876543210001101c00000ba9876543210001001180000ba9876534210000f01110000ba9876543210000f01090000ba9876243510000e00e00000ba9876543210000e00c40000ba9876543210000d00c20000ba9876543210000c00a40000ba9876243510000b00a20000ba9876543210000b00860000ba9876543210000a00640000ba9876243510000900620000ba9876543210000900460000a9b876543210000800260000a98b7654321000070019)
private theorem source586 : table11.word 586 = 0x602422632ce5b3 := by decide +kernel
private theorem verified586 : checkLocalExtensions 11 26 0x602422632ce5b3 targets586 witnesses586 = true := by
  decide +kernel
private theorem indices586 : checkTargetIndices table12 targets586 [235, 236, 754, 755, 1183, 1212, 1225, 1348, 1479, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590] = true := by
  decide +kernel
private theorem accepts586 : LocalRowAccepted (table11.word 586) :=
  acceptLocalRow source586 verified586 indices586

private def targets587 : Array ℕ := #[0x320244191992365b3, 0x38004c19e00cce5b3, 0x26044419e00cce5b3, 0x340084261932ce5b3, 0x241680062632ce5b3, 0x250680062632ce5b3, 0x241680092632ce5b3, 0x2c0084262632ce5b3, 0x1c0602422632ce5b3, 0x23700422632ce5b3, 0x32700422632ce5b3, 0x43700422632ce5b3, 0x52700422632ce5b3, 0x61700422632ce5b3, 0x62700422632ce5b3, 0x84f00422632ce5b3, 0xe0700422632ce5b3, 0x1c0700422632ce5b3, 0x221700422632ce5b3, 0x222700422632ce5b3]
private def witnesses587 : ℕ × ℕ := (34, 0xba9876243510001304600000ba9876543210001304440000ba98765432100012044200009ab8671435200005042400009ab8672435100004042200009ab8675042130006041800009ab8675342100006041100009ab8675432100006040900009ab867543210000404060000ba9876543210001103800000ab9876530214000803100000ab9876540213000803080000ab9876543210000803010000a82b97543610000202a00000a85b97243610000202840000a879b6143520000102240000a875b9204613000002180000a875b9234610000002110000a875b9243610000002090000ba9876543210001001c00000ba9876504213000f01180000ba9876534210000f01110000ba9876543210000f01090000ba9876243510000e00e00000ba9876543210000e00c40000ba9876543210000d00c20000ba9876543210000c00a40000ba9876243510000b00a20000ba9876543210000b00860000ba9876543210000a00640000ba9876243510000900620000ba9876543210000900460000a9b876543210000700260000a98b7654321000030019)
private theorem source587 : table11.word 587 = 0x700422632ce5b3 := by decide +kernel
private theorem verified587 : checkLocalExtensions 11 26 0x700422632ce5b3 targets587 witnesses587 = true := by
  decide +kernel
private theorem indices587 : checkTargetIndices table12 targets587 [240, 1186, 1213, 1349, 1466, 1467, 1478, 1480, 1585, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1600, 1601] = true := by
  decide +kernel
private theorem accepts587 : LocalRowAccepted (table11.word 587) :=
  acceptLocalRow source587 verified587 indices587

theorem localBlock48 (i : ℕ) (hi : 576 ≤ i ∧ i < 588) :
    LocalRowAccepted (table11.word i) := by
  by_cases h576 : i = 576
  · rw [h576]; exact accepts576
  by_cases h577 : i = 577
  · rw [h577]; exact accepts577
  by_cases h578 : i = 578
  · rw [h578]; exact accepts578
  by_cases h579 : i = 579
  · rw [h579]; exact accepts579
  by_cases h580 : i = 580
  · rw [h580]; exact accepts580
  by_cases h581 : i = 581
  · rw [h581]; exact accepts581
  by_cases h582 : i = 582
  · rw [h582]; exact accepts582
  by_cases h583 : i = 583
  · rw [h583]; exact accepts583
  by_cases h584 : i = 584
  · rw [h584]; exact accepts584
  by_cases h585 : i = 585
  · rw [h585]; exact accepts585
  by_cases h586 : i = 586
  · rw [h586]; exact accepts586
  rw [show i = 587 by omega]; exact accepts587
end Erdos23Residual25D12
