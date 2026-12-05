import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets384 : Array ℕ := #[]
private def witnesses384 : ℕ × ℕ := (0, 0x0)
private theorem source384 : table11.word 384 = 0xa1a01992365b3 := by decide +kernel
private theorem verified384 : checkLocalExtensions 11 26 0xa1a01992365b3 targets384 witnesses384 = true := by
  decide +kernel
private theorem indices384 : checkTargetIndices table12 targets384 [] = true := by
  decide +kernel
private theorem accepts384 : LocalRowAccepted (table11.word 384) :=
  acceptLocalRow source384 verified384 indices384

private def targets385 : Array ℕ := #[]
private def witnesses385 : ℕ × ℕ := (0, 0x0)
private theorem source385 : table11.word 385 = 0xc1a01992365b3 := by decide +kernel
private theorem verified385 : checkLocalExtensions 11 26 0xc1a01992365b3 targets385 witnesses385 = true := by
  decide +kernel
private theorem indices385 : checkTargetIndices table12 targets385 [] = true := by
  decide +kernel
private theorem accepts385 : LocalRowAccepted (table11.word 385) :=
  acceptLocalRow source385 verified385 indices385

private def targets386 : Array ℕ := #[]
private def witnesses386 : ℕ × ℕ := (0, 0x0)
private theorem source386 : table11.word 386 = 0x105a01992365b3 := by decide +kernel
private theorem verified386 : checkLocalExtensions 11 26 0x105a01992365b3 targets386 witnesses386 = true := by
  decide +kernel
private theorem indices386 : checkTargetIndices table12 targets386 [] = true := by
  decide +kernel
private theorem accepts386 : LocalRowAccepted (table11.word 386) :=
  acceptLocalRow source386 verified386 indices386

private def targets387 : Array ℕ := #[]
private def witnesses387 : ℕ × ℕ := (0, 0x0)
private theorem source387 : table11.word 387 = 0x121a01992365b3 := by decide +kernel
private theorem verified387 : checkLocalExtensions 11 26 0x121a01992365b3 targets387 witnesses387 = true := by
  decide +kernel
private theorem indices387 : checkTargetIndices table12 targets387 [] = true := by
  decide +kernel
private theorem accepts387 : LocalRowAccepted (table11.word 387) :=
  acceptLocalRow source387 verified387 indices387

private def targets388 : Array ℕ := #[]
private def witnesses388 : ℕ × ℕ := (0, 0x0)
private theorem source388 : table11.word 388 = 0x481a01992365b3 := by decide +kernel
private theorem verified388 : checkLocalExtensions 11 26 0x481a01992365b3 targets388 witnesses388 = true := by
  decide +kernel
private theorem indices388 : checkTargetIndices table12 targets388 [] = true := by
  decide +kernel
private theorem accepts388 : LocalRowAccepted (table11.word 388) :=
  acceptLocalRow source388 verified388 indices388

private def targets389 : Array ℕ := #[0x220b40191992365b3, 0x328304261992365b3, 0x220b40261992365b3, 0x220b40491992365b3, 0x220b40511992365b3, 0x224340511992365b3, 0x328244861992365b3, 0x220b40861992365b3, 0x300b08a21992365b3, 0x320b08a21992365b3, 0x220b41601992365b3, 0x120c83a01992365b3, 0x124483a01992365b3, 0x128483a01992365b3, 0x203483a01992365b3, 0x20c483a01992365b3, 0x211483a01992365b3, 0x241483a01992365b3, 0x248483a01992365b3]
private def witnesses389 : ℕ × ℕ := (44, 0x6a2b41978305000605a00000a9657b143820000905840000a9657b243810000905820000ba62791435800011058000006a1b974283050001052400006a2b97418305000105220000ba6279143850000e052000009a5b67482301000105060000ba9576843120001005040000ba9576843210001005020000a9687b143520000904a40000a9687b243510000904a20000ba6279143850001104a00000ba98765432100012049000009a8b45672301000604860000ba9876543120001104840000ba98765432100011048200009a8b67452301000104260000ba9876543120001004240000ba9876543210001004220000ba9876543210000f04180000ba9876543210000e04060000ba9876543210000d02500000ba9876543210000c02480000ba9876543210000b02410000a6b279140853000502180000a6b279143850000402110000a6b279143850000302090000a6b279143850000a02060000a6b279143850000701a00000a9657b143820000801840000a9657b243810000801820000a9b876543210000a01600000a6b179243850000201240000a6b279143850000201220000a9b576843210000201060000a9687b143520000800a40000a9687b243510000800a20000a9b876543210000700860000a9b876540213000500580000a9b876543210000400510000a9b876543210000300490000a9b876543210000200260000a9b87654321000000019)
private theorem source389 : table11.word 389 = 0x483a01992365b3 := by decide +kernel
private theorem verified389 : checkLocalExtensions 11 26 0x483a01992365b3 targets389 witnesses389 = true := by
  decide +kernel
private theorem indices389 : checkTargetIndices table12 targets389 [254, 379, 385, 458, 560, 561, 623, 640, 714, 717, 879, 919, 920, 921, 922, 923, 924, 925, 926] = true := by
  decide +kernel
private theorem accepts389 : LocalRowAccepted (table11.word 389) :=
  acceptLocalRow source389 verified389 indices389

private def targets390 : Array ℕ := #[0x228340191992365b3, 0x328340261992365b3, 0x228340261992365b3, 0x228340491992365b3, 0x228340511992365b3, 0x228340861992365b3, 0x328340861992365b3, 0x308308a21992365b3, 0x328308a21992365b3, 0x228341601992365b3, 0x128483a01992365b3, 0x1284a1a01992365b3, 0x2034a1a01992365b3, 0x204ca1a01992365b3, 0x2114a1a01992365b3, 0x2414a1a01992365b3]
private def witnesses390 : ℕ × ℕ := (43, 0xa6b279143850000605a00000a9657b143820000805840000a9657b243810000805820000ba6279143580000f05800000a6b179243850000105240000a6b279143850000105220000ba6279143850000c05200000a9b576843210000105060000ba9576843120000e05040000ba9576843210000e05020000a9687b143520000804a40000a9687b243510000804a20000ba6279143850000f04a00000a9b876543210000604860000ba9876543120000f04840000ba9876543210000f04820000a9b876543210000104260000ba9876543120000e04240000ba9876543210000e04220000ba9876543210000d04090000ba9876543210000c04060000ba9876543210000b02500000ab9876540213000a02480000ab9876543210000a02410000a6b279140853000402180000a6b279143850000402110000a6b279143850000302090000a6b279143850000902060000a6b279143850000501a00000a9657b143820000701840000a9657b243810000701820000a9b876543210000901600000a6b179243850000201240000a6b279143850000201220000a9b576843210000201060000a9687b143520000700a40000a9687b243510000700a20000a9b876543210000500860000a9b876540213000400580000a9b876543210000400510000a9b876543210000300490000a9b876543210000200260000a9b87654321000000019)
private theorem source390 : table11.word 390 = 0x4a1a01992365b3 := by decide +kernel
private theorem verified390 : checkLocalExtensions 11 26 0x4a1a01992365b3 targets390 witnesses390 = true := by
  decide +kernel
private theorem indices390 : checkTargetIndices table12 targets390 [255, 359, 386, 459, 562, 641, 643, 715, 718, 880, 921, 927, 928, 929, 930, 931] = true := by
  decide +kernel
private theorem accepts390 : LocalRowAccepted (table11.word 390) :=
  acceptLocalRow source390 verified390 indices390

private def targets391 : Array ℕ := #[]
private def witnesses391 : ℕ × ℕ := (0, 0x0)
private theorem source391 : table11.word 391 = 0xa3a05092365b3 := by decide +kernel
private theorem verified391 : checkLocalExtensions 11 26 0xa3a05092365b3 targets391 witnesses391 = true := by
  decide +kernel
private theorem indices391 : checkTargetIndices table12 targets391 [] = true := by
  decide +kernel
private theorem accepts391 : LocalRowAccepted (table11.word 391) :=
  acceptLocalRow source391 verified391 indices391

private def targets392 : Array ℕ := #[0x94f026816d0a4873, 0x3482486219c48a5b3, 0x328341a05092365b3, 0x39019019c10c365b3]
private def witnesses392 : ℕ × ℕ := (7, 0xba987654321000020650000084a29b56017300010648000084a29b56317000010641000086a29b74015300010618000086a29b74315000010611000086a4219b73050003060900003ba29876540100000606)
private theorem source392 : table11.word 392 = 0x341a05092365b3 := by decide +kernel
private theorem verified392 : checkLocalExtensions 11 26 0x341a05092365b3 targets392 witnesses392 = true := by
  decide +kernel
private theorem indices392 : checkTargetIndices table12 targets392 [2, 138, 148, 150] = true := by
  decide +kernel
private theorem accepts392 : LocalRowAccepted (table11.word 392) :=
  acceptLocalRow source392 verified392 indices392

private def targets393 : Array ℕ := #[]
private def witnesses393 : ℕ × ℕ := (0, 0x0)
private theorem source393 : table11.word 393 = 0xa3906092365b3 := by decide +kernel
private theorem verified393 : checkLocalExtensions 11 26 0xa3906092365b3 targets393 witnesses393 = true := by
  decide +kernel
private theorem indices393 : checkTargetIndices table12 targets393 [] = true := by
  decide +kernel
private theorem accepts393 : LocalRowAccepted (table11.word 393) :=
  acceptLocalRow source393 verified393 indices393

private def targets394 : Array ℕ := #[0x3c00e04619e0499b3, 0x3422847019e0499b3, 0x330321906092365b3]
private def witnesses394 : ℕ × ℕ := (7, 0xba987654321000020660000085a094b7263100010648000085a394b7260100010641000086a197b4352000010624000086a297b435100001062200008a5694b723010000060900008a6597b4321000000606)
private theorem source394 : table11.word 394 = 0x321906092365b3 := by decide +kernel
private theorem verified394 : checkLocalExtensions 11 26 0x321906092365b3 targets394 witnesses394 = true := by
  decide +kernel
private theorem indices394 : checkTargetIndices table12 targets394 [19, 28, 149] = true := by
  decide +kernel
private theorem accepts394 : LocalRowAccepted (table11.word 394) :=
  acceptLocalRow source394 verified394 indices394

private def targets395 : Array ℕ := #[]
private def witnesses395 : ℕ × ℕ := (0, 0x0)
private theorem source395 : table11.word 395 = 0x700225192365b3 := by decide +kernel
private theorem verified395 : checkLocalExtensions 11 26 0x700225192365b3 targets395 witnesses395 = true := by
  decide +kernel
private theorem indices395 : checkTargetIndices table12 targets395 [] = true := by
  decide +kernel
private theorem accepts395 : LocalRowAccepted (table11.word 395) :=
  acceptLocalRow source395 verified395 indices395

theorem localBlock32 (i : ℕ) (hi : 384 ≤ i ∧ i < 396) :
    LocalRowAccepted (table11.word i) := by
  by_cases h384 : i = 384
  · rw [h384]; exact accepts384
  by_cases h385 : i = 385
  · rw [h385]; exact accepts385
  by_cases h386 : i = 386
  · rw [h386]; exact accepts386
  by_cases h387 : i = 387
  · rw [h387]; exact accepts387
  by_cases h388 : i = 388
  · rw [h388]; exact accepts388
  by_cases h389 : i = 389
  · rw [h389]; exact accepts389
  by_cases h390 : i = 390
  · rw [h390]; exact accepts390
  by_cases h391 : i = 391
  · rw [h391]; exact accepts391
  by_cases h392 : i = 392
  · rw [h392]; exact accepts392
  by_cases h393 : i = 393
  · rw [h393]; exact accepts393
  by_cases h394 : i = 394
  · rw [h394]; exact accepts394
  rw [show i = 395 by omega]; exact accepts395
end Erdos23Residual25D12
