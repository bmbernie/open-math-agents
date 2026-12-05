import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets504 : Array ℕ := #[0xa36c08619e0499b3, 0x2430338970e0499b3, 0x3012c1601992365b3, 0x23040d601992365b3, 0x2811c019e00cce5b3, 0x3811c019e00cce5b3, 0x2811c026e00cce5b3, 0x25020c26e00cce5b3, 0x26020c26e00cce5b3, 0x1811c0e0e00cce5b3, 0x3811c0e0e00cce5b3, 0x18120ce0e00cce5b3, 0x181602e0e00cce5b3, 0x181604e0e00cce5b3, 0x182604e0e00cce5b3, 0x204e04e0e00cce5b3, 0x212604e0e00cce5b3, 0x230604e0e00cce5b3, 0x240e04e0e00cce5b3, 0x250604e0e00cce5b3]
private def witnesses504 : ℕ × ℕ := (39, 0xab9876543210000a04e00000ba9875643210001304c00000ba9876543210001304a00000209a78b16435000104980000239a78b16405000104910000ba9876530214001204900000249a78b16305000104890000ba9876540213001204880000ba98765432100012048100004792a18b3650000004640000ba9876543210001104600000ba9875643210001004440000ba9876543210001004240000a9b876543210000504190000ba9876504213000f04180000ba9876534210000f04110000ba9876543210000f04090000ab9876530214000c03100000ab9876540213000c03080000ba9876543210000e03040000ba9876543210000d03020000ab9876543210000c03010000a872b9104653000302180000a872b9134650000302110000a872b9143650000302090000ab8976543210000b02060000a972b8104653000301180000a972b8134650000301110000a972b8143650000301090000ab9876543210000b01060000ab9876543210000900e00000a986b7504213000200980000a986b7534210000200910000a986b7543210000200890000a9b781243650000800640000a9b782143650000700620000a9b875643210000600460000a9b876543210000600260000a9b87654321000040019)
private theorem source504 : table11.word 504 = 0x604e0e00cce5b3 := by decide +kernel
private theorem verified504 : checkLocalExtensions 11 26 0x604e0e00cce5b3 targets504 witnesses504 = true := by
  decide +kernel
private theorem indices504 : checkTargetIndices table12 targets504 [53, 81, 870, 891, 1195, 1197, 1250, 1257, 1258, 1291, 1294, 1297, 1300, 1308, 1309, 1310, 1311, 1312, 1313, 1314] = true := by
  decide +kernel
private theorem accepts504 : LocalRowAccepted (table11.word 504) :=
  acceptLocalRow source504 verified504 indices504

private def targets505 : Array ℕ := #[]
private def witnesses505 : ℕ × ℕ := (0, 0x0)
private theorem source505 : table11.word 505 = 0x700600632ce5b3 := by decide +kernel
private theorem verified505 : checkLocalExtensions 11 26 0x700600632ce5b3 targets505 witnesses505 = true := by
  decide +kernel
private theorem indices505 : checkTargetIndices table12 targets505 [] = true := by
  decide +kernel
private theorem accepts505 : LocalRowAccepted (table11.word 505) :=
  acceptLocalRow source505 verified505 indices505

private def targets506 : Array ℕ := #[]
private def witnesses506 : ℕ × ℕ := (0, 0x0)
private theorem source506 : table11.word 506 = 0xc061932ce5b3 := by decide +kernel
private theorem verified506 : checkLocalExtensions 11 26 0xc061932ce5b3 targets506 witnesses506 = true := by
  decide +kernel
private theorem indices506 : checkTargetIndices table12 targets506 [] = true := by
  decide +kernel
private theorem accepts506 : LocalRowAccepted (table11.word 506) :=
  acceptLocalRow source506 verified506 indices506

private def targets507 : Array ℕ := #[]
private def witnesses507 : ℕ × ℕ := (0, 0x0)
private theorem source507 : table11.word 507 = 0x12061932ce5b3 := by decide +kernel
private theorem verified507 : checkLocalExtensions 11 26 0x12061932ce5b3 targets507 witnesses507 = true := by
  decide +kernel
private theorem indices507 : checkTargetIndices table12 targets507 [] = true := by
  decide +kernel
private theorem accepts507 : LocalRowAccepted (table11.word 507) :=
  acceptLocalRow source507 verified507 indices507

private def targets508 : Array ℕ := #[]
private def witnesses508 : ℕ × ℕ := (0, 0x0)
private theorem source508 : table11.word 508 = 0x44061932ce5b3 := by decide +kernel
private theorem verified508 : checkLocalExtensions 11 26 0x44061932ce5b3 targets508 witnesses508 = true := by
  decide +kernel
private theorem indices508 : checkTargetIndices table12 targets508 [] = true := by
  decide +kernel
private theorem accepts508 : LocalRowAccepted (table11.word 508) :=
  acceptLocalRow source508 verified508 indices508

private def targets509 : Array ℕ := #[]
private def witnesses509 : ℕ × ℕ := (0, 0x0)
private theorem source509 : table11.word 509 = 0xc0061932ce5b3 := by decide +kernel
private theorem verified509 : checkLocalExtensions 11 26 0xc0061932ce5b3 targets509 witnesses509 = true := by
  decide +kernel
private theorem indices509 : checkTargetIndices table12 targets509 [] = true := by
  decide +kernel
private theorem accepts509 : LocalRowAccepted (table11.word 509) :=
  acceptLocalRow source509 verified509 indices509

private def targets510 : Array ℕ := #[]
private def witnesses510 : ℕ × ℕ := (0, 0x0)
private theorem source510 : table11.word 510 = 0x402061932ce5b3 := by decide +kernel
private theorem verified510 : checkLocalExtensions 11 26 0x402061932ce5b3 targets510 witnesses510 = true := by
  decide +kernel
private theorem indices510 : checkTargetIndices table12 targets510 [] = true := by
  decide +kernel
private theorem accepts510 : LocalRowAccepted (table11.word 510) :=
  acceptLocalRow source510 verified510 indices510

private def targets511 : Array ℕ := #[]
private def witnesses511 : ℕ × ℕ := (0, 0x0)
private theorem source511 : table11.word 511 = 0x440061932ce5b3 := by decide +kernel
private theorem verified511 : checkLocalExtensions 11 26 0x440061932ce5b3 targets511 witnesses511 = true := by
  decide +kernel
private theorem indices511 : checkTargetIndices table12 targets511 [] = true := by
  decide +kernel
private theorem accepts511 : LocalRowAccepted (table11.word 511) :=
  acceptLocalRow source511 verified511 indices511

private def targets512 : Array ℕ := #[]
private def witnesses512 : ℕ × ℕ := (0, 0x0)
private theorem source512 : table11.word 512 = 0x12091932ce5b3 := by decide +kernel
private theorem verified512 : checkLocalExtensions 11 26 0x12091932ce5b3 targets512 witnesses512 = true := by
  decide +kernel
private theorem indices512 : checkTargetIndices table12 targets512 [] = true := by
  decide +kernel
private theorem accepts512 : LocalRowAccepted (table11.word 512) :=
  acceptLocalRow source512 verified512 indices512

private def targets513 : Array ℕ := #[]
private def witnesses513 : ℕ × ℕ := (0, 0x0)
private theorem source513 : table11.word 513 = 0x22091932ce5b3 := by decide +kernel
private theorem verified513 : checkLocalExtensions 11 26 0x22091932ce5b3 targets513 witnesses513 = true := by
  decide +kernel
private theorem indices513 : checkTargetIndices table12 targets513 [] = true := by
  decide +kernel
private theorem accepts513 : LocalRowAccepted (table11.word 513) :=
  acceptLocalRow source513 verified513 indices513

private def targets514 : Array ℕ := #[]
private def witnesses514 : ℕ × ℕ := (0, 0x0)
private theorem source514 : table11.word 514 = 0x404091932ce5b3 := by decide +kernel
private theorem verified514 : checkLocalExtensions 11 26 0x404091932ce5b3 targets514 witnesses514 = true := by
  decide +kernel
private theorem indices514 : checkTargetIndices table12 targets514 [] = true := by
  decide +kernel
private theorem accepts514 : LocalRowAccepted (table11.word 514) :=
  acceptLocalRow source514 verified514 indices514

private def targets515 : Array ℕ := #[]
private def witnesses515 : ℕ × ℕ := (0, 0x0)
private theorem source515 : table11.word 515 = 0x420091932ce5b3 := by decide +kernel
private theorem verified515 : checkLocalExtensions 11 26 0x420091932ce5b3 targets515 witnesses515 = true := by
  decide +kernel
private theorem indices515 : checkTargetIndices table12 targets515 [] = true := by
  decide +kernel
private theorem accepts515 : LocalRowAccepted (table11.word 515) :=
  acceptLocalRow source515 verified515 indices515

theorem localBlock42 (i : ℕ) (hi : 504 ≤ i ∧ i < 516) :
    LocalRowAccepted (table11.word i) := by
  by_cases h504 : i = 504
  · rw [h504]; exact accepts504
  by_cases h505 : i = 505
  · rw [h505]; exact accepts505
  by_cases h506 : i = 506
  · rw [h506]; exact accepts506
  by_cases h507 : i = 507
  · rw [h507]; exact accepts507
  by_cases h508 : i = 508
  · rw [h508]; exact accepts508
  by_cases h509 : i = 509
  · rw [h509]; exact accepts509
  by_cases h510 : i = 510
  · rw [h510]; exact accepts510
  by_cases h511 : i = 511
  · rw [h511]; exact accepts511
  by_cases h512 : i = 512
  · rw [h512]; exact accepts512
  by_cases h513 : i = 513
  · rw [h513]; exact accepts513
  by_cases h514 : i = 514
  · rw [h514]; exact accepts514
  rw [show i = 515 by omega]; exact accepts515
end Erdos23Residual25D12
