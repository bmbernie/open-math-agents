import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets720 : Array ℕ := #[]
private def witnesses720 : ℕ × ℕ := (0, 0x0)
private theorem source720 : table11.word 720 = 0x18181424cce5b3 := by decide +kernel
private theorem verified720 : checkLocalExtensions 11 26 0x18181424cce5b3 targets720 witnesses720 = true := by
  decide +kernel
private theorem indices720 : checkTargetIndices table12 targets720 [] = true := by
  decide +kernel
private theorem accepts720 : LocalRowAccepted (table11.word 720) :=
  acceptLocalRow source720 verified720 indices720

private def targets721 : Array ℕ := #[]
private def witnesses721 : ℕ × ℕ := (0, 0x0)
private theorem source721 : table11.word 721 = 0x20381424cce5b3 := by decide +kernel
private theorem verified721 : checkLocalExtensions 11 26 0x20381424cce5b3 targets721 witnesses721 = true := by
  decide +kernel
private theorem indices721 : checkTargetIndices table12 targets721 [] = true := by
  decide +kernel
private theorem accepts721 : LocalRowAccepted (table11.word 721) :=
  acceptLocalRow source721 verified721 indices721

private def targets722 : Array ℕ := #[]
private def witnesses722 : ℕ × ℕ := (0, 0x0)
private theorem source722 : table11.word 722 = 0x20981424cce5b3 := by decide +kernel
private theorem verified722 : checkLocalExtensions 11 26 0x20981424cce5b3 targets722 witnesses722 = true := by
  decide +kernel
private theorem indices722 : checkTargetIndices table12 targets722 [] = true := by
  decide +kernel
private theorem accepts722 : LocalRowAccepted (table11.word 722) :=
  acceptLocalRow source722 verified722 indices722

private def targets723 : Array ℕ := #[]
private def witnesses723 : ℕ × ℕ := (0, 0x0)
private theorem source723 : table11.word 723 = 0x21181424cce5b3 := by decide +kernel
private theorem verified723 : checkLocalExtensions 11 26 0x21181424cce5b3 targets723 witnesses723 = true := by
  decide +kernel
private theorem indices723 : checkTargetIndices table12 targets723 [] = true := by
  decide +kernel
private theorem accepts723 : LocalRowAccepted (table11.word 723) :=
  acceptLocalRow source723 verified723 indices723

private def targets724 : Array ℕ := #[]
private def witnesses724 : ℕ × ℕ := (0, 0x0)
private theorem source724 : table11.word 724 = 0x30181424cce5b3 := by decide +kernel
private theorem verified724 : checkLocalExtensions 11 26 0x30181424cce5b3 targets724 witnesses724 = true := by
  decide +kernel
private theorem indices724 : checkTargetIndices table12 targets724 [] = true := by
  decide +kernel
private theorem accepts724 : LocalRowAccepted (table11.word 724) :=
  acceptLocalRow source724 verified724 indices724

private def targets725 : Array ℕ := #[0x1cf047019e0499b3, 0x320a44861992365b3, 0x328244861992365b3, 0x120c83221992365b3, 0x203483221992365b3, 0x1284a1221992365b3, 0x2034a1221992365b3, 0x32130381424cce5b3, 0x304b41a05192365b3, 0x180e0226e00cce5b3, 0x23060226e00cce5b3, 0x180e02422632ce5b3, 0x221602422632ce5b3, 0xc088d81424cce5b3, 0x12108d81424cce5b3, 0xc08c981424cce5b3, 0x1210c981424cce5b3, 0xc0b0381424cce5b3, 0xc430381424cce5b3, 0x12130381424cce5b3, 0x12230381424cce5b3, 0x30130381424cce5b3, 0x30230381424cce5b3, 0x30430381424cce5b3, 0x32030381424cce5b3]
private def witnesses725 : ℕ × ℕ := (42, 0x24365b187a9000080660000054362b187a90000806440000ba9876543210000706420000ba987654321000180640000086a4b9315702000206240000684a239b7510000106220000ba987624351000160620000058a69b704213000006180000ba9876534210001706100000ba9876543210001706080000684a539b7210000106060000ba9876543210001606040000ba9876543210001506020000b9a876243510001404600000b9a876543210001404440000b9a8765432100013044200009864ba3157020006042400009864ba325701000404220000986ab7052431000a041800009864ba352701000404060000ba9876243510001402600000ba9876543210001402440000ba9876543210001302420000a864b9315702000602240000a864b9325701000402220000a869b7052431000a02180000a864b9352701000402060000ba9876534210001201900000ba9876543210001201880000ba9876543210001101810000a978b6143520000901240000a975b8204613000501180000a975b8234610000301110000a975b8243610000301090000ab8967452301001000980000ab8967352401000e00910000ab8967452301000e00890000ab9876543210000f00640000ab9876243510000d00620000ab9876543210000d00460000a896b7452301000c00260000a987b6543210000b0019)
private theorem source725 : table11.word 725 = 0x30381424cce5b3 := by decide +kernel
private theorem verified725 : checkLocalExtensions 11 26 0x30381424cce5b3 targets725 witnesses725 = true := by
  decide +kernel
private theorem indices725 : checkTargetIndices table12 targets725 [33, 378, 623, 822, 827, 836, 839, 967, 1009, 1281, 1284, 1583, 1586, 2228, 2230, 2241, 2243, 2253, 2254, 2255, 2256, 2257, 2258, 2259, 2260] = true := by
  decide +kernel
private theorem accepts725 : LocalRowAccepted (table11.word 725) :=
  acceptLocalRow source725 verified725 indices725

private def targets726 : Array ℕ := #[0x2130339864c48a5b3, 0x320a48a21992365b3, 0x328248a21992365b3, 0x124483221992365b3, 0x128483221992365b3, 0x212483221992365b3, 0x2124a1221992365b3, 0x304b41a05192365b3, 0x18460226e00cce5b3, 0x22160226e00cce5b3, 0x184602422632ce5b3, 0x222602422632ce5b3, 0xc408d81424cce5b3, 0x12208d81424cce5b3, 0x13008d81424cce5b3, 0xc40c981424cce5b3, 0xc430381424cce5b3, 0x12230381424cce5b3, 0xc831181424cce5b3, 0x12231181424cce5b3, 0x30131181424cce5b3, 0x30231181424cce5b3, 0x30831181424cce5b3, 0x32031181424cce5b3]
private def witnesses726 : ℕ × ℕ := (40, 0x42ab8967351000000660000045ab8967321000000644000045273a096b81000706420000ba987654321000170640000086a4b931507200020624000086a4b9325071000106220000ba9876243510001506200000ba987654321000160610000086a4b9352071000106060000ba9876543210001506040000ba98765432100014060200009b8a674250310013046000009b8a674520310013044400009b8a674520310011044200009864ba0157320006042400009864ba025731000504220000986ab73524010009041100009864ba052731000504060000ba9876243510001302600000ba9876543210001302440000ab8967452301001102420000a864b9315702000602240000a864b9325701000502220000a869b7052431000902180000a864b9352701000502060000ba98765432100012019000009ba876540213001001880000ab9876543210001001810000a978b61435200008012400009a75b8204613000401180000a975b8234610000401110000a975b82436100003010900009b8a67052431000e00980000ab8967352401000e00910000ab8967452301000d00890000ab9876543210000f00640000ab9876243510000c00620000ab9876543210000c00460000a896b7452301000b00260000a987b6543210000a0019)
private theorem source726 : table11.word 726 = 0x31181424cce5b3 := by decide +kernel
private theorem verified726 : checkLocalExtensions 11 26 0x31181424cce5b3 targets726 witnesses726 = true := by
  decide +kernel
private theorem indices726 : checkTargetIndices table12 targets726 [108, 686, 687, 823, 824, 830, 841, 1009, 1282, 1283, 1584, 1587, 2229, 2231, 2232, 2242, 2254, 2256, 2261, 2262, 2263, 2264, 2265, 2266] = true := by
  decide +kernel
private theorem accepts726 : LocalRowAccepted (table11.word 726) :=
  acceptLocalRow source726 verified726 indices726

private def targets727 : Array ℕ := #[]
private def witnesses727 : ℕ × ℕ := (0, 0x0)
private theorem source727 : table11.word 727 = 0xc06464cce5b3 := by decide +kernel
private theorem verified727 : checkLocalExtensions 11 26 0xc06464cce5b3 targets727 witnesses727 = true := by
  decide +kernel
private theorem indices727 : checkTargetIndices table12 targets727 [] = true := by
  decide +kernel
private theorem accepts727 : LocalRowAccepted (table11.word 727) :=
  acceptLocalRow source727 verified727 indices727

private def targets728 : Array ℕ := #[]
private def witnesses728 : ℕ × ℕ := (0, 0x0)
private theorem source728 : table11.word 728 = 0x1206464cce5b3 := by decide +kernel
private theorem verified728 : checkLocalExtensions 11 26 0x1206464cce5b3 targets728 witnesses728 = true := by
  decide +kernel
private theorem indices728 : checkTargetIndices table12 targets728 [] = true := by
  decide +kernel
private theorem accepts728 : LocalRowAccepted (table11.word 728) :=
  acceptLocalRow source728 verified728 indices728

private def targets729 : Array ℕ := #[]
private def witnesses729 : ℕ × ℕ := (0, 0x0)
private theorem source729 : table11.word 729 = 0x4406464cce5b3 := by decide +kernel
private theorem verified729 : checkLocalExtensions 11 26 0x4406464cce5b3 targets729 witnesses729 = true := by
  decide +kernel
private theorem indices729 : checkTargetIndices table12 targets729 [] = true := by
  decide +kernel
private theorem accepts729 : LocalRowAccepted (table11.word 729) :=
  acceptLocalRow source729 verified729 indices729

private def targets730 : Array ℕ := #[]
private def witnesses730 : ℕ × ℕ := (0, 0x0)
private theorem source730 : table11.word 730 = 0xc006464cce5b3 := by decide +kernel
private theorem verified730 : checkLocalExtensions 11 26 0xc006464cce5b3 targets730 witnesses730 = true := by
  decide +kernel
private theorem indices730 : checkTargetIndices table12 targets730 [] = true := by
  decide +kernel
private theorem accepts730 : LocalRowAccepted (table11.word 730) :=
  acceptLocalRow source730 verified730 indices730

private def targets731 : Array ℕ := #[]
private def witnesses731 : ℕ × ℕ := (0, 0x0)
private theorem source731 : table11.word 731 = 0x10206464cce5b3 := by decide +kernel
private theorem verified731 : checkLocalExtensions 11 26 0x10206464cce5b3 targets731 witnesses731 = true := by
  decide +kernel
private theorem indices731 : checkTargetIndices table12 targets731 [] = true := by
  decide +kernel
private theorem accepts731 : LocalRowAccepted (table11.word 731) :=
  acceptLocalRow source731 verified731 indices731

theorem localBlock60 (i : ℕ) (hi : 720 ≤ i ∧ i < 732) :
    LocalRowAccepted (table11.word i) := by
  by_cases h720 : i = 720
  · rw [h720]; exact accepts720
  by_cases h721 : i = 721
  · rw [h721]; exact accepts721
  by_cases h722 : i = 722
  · rw [h722]; exact accepts722
  by_cases h723 : i = 723
  · rw [h723]; exact accepts723
  by_cases h724 : i = 724
  · rw [h724]; exact accepts724
  by_cases h725 : i = 725
  · rw [h725]; exact accepts725
  by_cases h726 : i = 726
  · rw [h726]; exact accepts726
  by_cases h727 : i = 727
  · rw [h727]; exact accepts727
  by_cases h728 : i = 728
  · rw [h728]; exact accepts728
  by_cases h729 : i = 729
  · rw [h729]; exact accepts729
  by_cases h730 : i = 730
  · rw [h730]; exact accepts730
  rw [show i = 731 by omega]; exact accepts731
end Erdos23Residual25D12
