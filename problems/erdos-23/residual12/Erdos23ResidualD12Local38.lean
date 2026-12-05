import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets444 : Array ℕ := #[]
private def witnesses444 : ℕ × ℕ := (0, 0x0)
private theorem source444 : table11.word 444 = 0x1c1c0220cce5b3 := by decide +kernel
private theorem verified444 : checkLocalExtensions 11 26 0x1c1c0220cce5b3 targets444 witnesses444 = true := by
  decide +kernel
private theorem indices444 : checkTargetIndices table12 targets444 [] = true := by
  decide +kernel
private theorem accepts444 : LocalRowAccepted (table11.word 444) :=
  acceptLocalRow source444 verified444 indices444

private def targets445 : Array ℕ := #[0x20b7026816d0a4873, 0x3c00e07019e0499b3, 0x340a0c7019e0499b3]
private def witnesses445 : ℕ × ℕ := (6, 0x46a39b85721000000624000024370651ab8900010622000085a097b6243100020618000085a397b6240100020611000085a497b6230100020609000054380621ab7900010606)
private theorem source445 : table11.word 445 = 0x381c0220cce5b3 := by decide +kernel
private theorem verified445 : checkLocalExtensions 11 26 0x381c0220cce5b3 targets445 witnesses445 = true := by
  decide +kernel
private theorem indices445 : checkTargetIndices table12 targets445 [4, 25, 26] = true := by
  decide +kernel
private theorem accepts445 : LocalRowAccepted (table11.word 445) :=
  acceptLocalRow source445 verified445 indices445

private def targets446 : Array ℕ := #[0x20b7026816d0a4873, 0x33020c9819c48a5b3]
private def witnesses446 : ℕ × ℕ := (4, 0x46b39a857210000005c0000096a3b875204100010590000096a4b875203100010588000096a4b875230100010581)
private theorem source446 : table11.word 446 = 0x449c0220cce5b3 := by decide +kernel
private theorem verified446 : checkLocalExtensions 11 26 0x449c0220cce5b3 targets446 witnesses446 = true := by
  decide +kernel
private theorem indices446 : checkTargetIndices table12 targets446 [4, 143] = true := by
  decide +kernel
private theorem accepts446 : LocalRowAccepted (table11.word 446) :=
  acceptLocalRow source446 verified446 indices446

private def targets447 : Array ℕ := #[]
private def witnesses447 : ℕ × ℕ := (0, 0x0)
private theorem source447 : table11.word 447 = 0x3381600cce5b3 := by decide +kernel
private theorem verified447 : checkLocalExtensions 11 26 0x3381600cce5b3 targets447 witnesses447 = true := by
  decide +kernel
private theorem indices447 : checkTargetIndices table12 targets447 [] = true := by
  decide +kernel
private theorem accepts447 : LocalRowAccepted (table11.word 447) :=
  acceptLocalRow source447 verified447 indices447

private def targets448 : Array ℕ := #[]
private def witnesses448 : ℕ × ℕ := (0, 0x0)
private theorem source448 : table11.word 448 = 0x4d81600cce5b3 := by decide +kernel
private theorem verified448 : checkLocalExtensions 11 26 0x4d81600cce5b3 targets448 witnesses448 = true := by
  decide +kernel
private theorem indices448 : checkTargetIndices table12 targets448 [] = true := by
  decide +kernel
private theorem accepts448 : LocalRowAccepted (table11.word 448) :=
  acceptLocalRow source448 verified448 indices448

private def targets449 : Array ℕ := #[]
private def witnesses449 : ℕ × ℕ := (0, 0x0)
private theorem source449 : table11.word 449 = 0x1c181600cce5b3 := by decide +kernel
private theorem verified449 : checkLocalExtensions 11 26 0x1c181600cce5b3 targets449 witnesses449 = true := by
  decide +kernel
private theorem indices449 : checkTargetIndices table12 targets449 [] = true := by
  decide +kernel
private theorem accepts449 : LocalRowAccepted (table11.word 449) :=
  acceptLocalRow source449 verified449 indices449

private def targets450 : Array ℕ := #[0x3c00e01919e0499b3, 0x34420c6219c48a5b3, 0x39018219c10c365b3]
private def witnesses450 : ℕ × ℕ := (7, 0x7a29b814365000020660000085a497b1630200010644000085a497b2630100010642000086a497b1530200010624000086a497b253010001062200008a659b7042130000061800008a69b754321000020606)
private theorem source450 : table11.word 450 = 0x30381600cce5b3 := by decide +kernel
private theorem verified450 : checkLocalExtensions 11 26 0x30381600cce5b3 targets450 witnesses450 = true := by
  decide +kernel
private theorem indices450 : checkTargetIndices table12 targets450 [5, 135, 145] = true := by
  decide +kernel
private theorem accepts450 : LocalRowAccepted (table11.word 450) :=
  acceptLocalRow source450 verified450 indices450

private def targets451 : Array ℕ := #[0x34420c6419c48a5b3, 0x39019019c10c365b3]
private def witnesses451 : ℕ × ℕ := (6, 0x7a29b814365000010660000085a497b1630200000644000085a497b2630100000642000086a497b1530200000624000086a497b253010000062200008a69b754321000010606)
private theorem source451 : table11.word 451 = 0x31181600cce5b3 := by decide +kernel
private theorem verified451 : checkLocalExtensions 11 26 0x31181600cce5b3 targets451 witnesses451 = true := by
  decide +kernel
private theorem indices451 : checkTargetIndices table12 targets451 [141, 150] = true := by
  decide +kernel
private theorem accepts451 : LocalRowAccepted (table11.word 451) :=
  acceptLocalRow source451 verified451 indices451

private def targets452 : Array ℕ := #[]
private def witnesses452 : ℕ × ℕ := (0, 0x0)
private theorem source452 : table11.word 452 = 0x4c006e00cce5b3 := by decide +kernel
private theorem verified452 : checkLocalExtensions 11 26 0x4c006e00cce5b3 targets452 witnesses452 = true := by
  decide +kernel
private theorem indices452 : checkTargetIndices table12 targets452 [] = true := by
  decide +kernel
private theorem accepts452 : LocalRowAccepted (table11.word 452) :=
  acceptLocalRow source452 verified452 indices452

private def targets453 : Array ℕ := #[]
private def witnesses453 : ℕ × ℕ := (0, 0x0)
private theorem source453 : table11.word 453 = 0x48822e00cce5b3 := by decide +kernel
private theorem verified453 : checkLocalExtensions 11 26 0x48822e00cce5b3 targets453 witnesses453 = true := by
  decide +kernel
private theorem indices453 : checkTargetIndices table12 targets453 [] = true := by
  decide +kernel
private theorem accepts453 : LocalRowAccepted (table11.word 453) :=
  acceptLocalRow source453 verified453 indices453

private def targets454 : Array ℕ := #[]
private def witnesses454 : ℕ × ℕ := (0, 0x0)
private theorem source454 : table11.word 454 = 0xc19e00cce5b3 := by decide +kernel
private theorem verified454 : checkLocalExtensions 11 26 0xc19e00cce5b3 targets454 witnesses454 = true := by
  decide +kernel
private theorem indices454 : checkTargetIndices table12 targets454 [] = true := by
  decide +kernel
private theorem accepts454 : LocalRowAccepted (table11.word 454) :=
  acceptLocalRow source454 verified454 indices454

private def targets455 : Array ℕ := #[]
private def witnesses455 : ℕ × ℕ := (0, 0x0)
private theorem source455 : table11.word 455 = 0x1219e00cce5b3 := by decide +kernel
private theorem verified455 : checkLocalExtensions 11 26 0x1219e00cce5b3 targets455 witnesses455 = true := by
  decide +kernel
private theorem indices455 : checkTargetIndices table12 targets455 [] = true := by
  decide +kernel
private theorem accepts455 : LocalRowAccepted (table11.word 455) :=
  acceptLocalRow source455 verified455 indices455

theorem localBlock37 (i : ℕ) (hi : 444 ≤ i ∧ i < 456) :
    LocalRowAccepted (table11.word i) := by
  by_cases h444 : i = 444
  · rw [h444]; exact accepts444
  by_cases h445 : i = 445
  · rw [h445]; exact accepts445
  by_cases h446 : i = 446
  · rw [h446]; exact accepts446
  by_cases h447 : i = 447
  · rw [h447]; exact accepts447
  by_cases h448 : i = 448
  · rw [h448]; exact accepts448
  by_cases h449 : i = 449
  · rw [h449]; exact accepts449
  by_cases h450 : i = 450
  · rw [h450]; exact accepts450
  by_cases h451 : i = 451
  · rw [h451]; exact accepts451
  by_cases h452 : i = 452
  · rw [h452]; exact accepts452
  by_cases h453 : i = 453
  · rw [h453]; exact accepts453
  by_cases h454 : i = 454
  · rw [h454]; exact accepts454
  rw [show i = 455 by omega]; exact accepts455
end Erdos23Residual25D12
