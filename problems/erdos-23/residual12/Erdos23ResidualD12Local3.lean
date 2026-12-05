import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets24 : Array ℕ := #[0x3412c02919e0499b3]
private def witnesses24 : ℕ × ℕ := (2, 0xba9876543120000006840000ba987654321000000682)
private theorem source24 : table11.word 24 = 0x2c02919e0499b3 := by decide +kernel
private theorem verified24 : checkLocalExtensions 11 26 0x2c02919e0499b3 targets24 witnesses24 = true := by
  decide +kernel
private theorem indices24 : checkTargetIndices table12 targets24 [13] = true := by
  decide +kernel
private theorem accepts24 : LocalRowAccepted (table11.word 24) :=
  acceptLocalRow source24 verified24 indices24

private def targets25 : Array ℕ := #[0x3422842919e0499b3, 0x3412c02919e0499b3]
private def witnesses25 : ℕ × ℕ := (2, 0xab8976453210000106500000ab897645312000000644)
private theorem source25 : table11.word 25 = 0x3042919e0499b3 := by decide +kernel
private theorem verified25 : checkLocalExtensions 11 26 0x3042919e0499b3 targets25 witnesses25 = true := by
  decide +kernel
private theorem indices25 : checkTargetIndices table12 targets25 [12, 13] = true := by
  decide +kernel
private theorem accepts25 : LocalRowAccepted (table11.word 25) :=
  acceptLocalRow source25 verified25 indices25

private def targets26 : Array ℕ := #[]
private def witnesses26 : ℕ × ℕ := (0, 0x0)
private theorem source26 : table11.word 26 = 0x6042919e0499b3 := by decide +kernel
private theorem verified26 : checkLocalExtensions 11 26 0x6042919e0499b3 targets26 witnesses26 = true := by
  decide +kernel
private theorem indices26 : checkTargetIndices table12 targets26 [] = true := by
  decide +kernel
private theorem accepts26 : LocalRowAccepted (table11.word 26) :=
  acceptLocalRow source26 verified26 indices26

private def targets27 : Array ℕ := #[0x3a010c2919e0499b3, 0x3a01122919e0499b3]
private def witnesses27 : ℕ × ℕ := (2, 0xab9876543210000104890000ab987654321000000486)
private theorem source27 : table11.word 27 = 0x6802919e0499b3 := by decide +kernel
private theorem verified27 : checkLocalExtensions 11 26 0x6802919e0499b3 targets27 witnesses27 = true := by
  decide +kernel
private theorem indices27 : checkTargetIndices table12 targets27 [9, 11] = true := by
  decide +kernel
private theorem accepts27 : LocalRowAccepted (table11.word 27) :=
  acceptLocalRow source27 verified27 indices27

private def targets28 : Array ℕ := #[0x94f026816d0a4873, 0x3c008c2919e0499b3]
private def witnesses28 : ℕ × ℕ := (2, 0x26b37a594810000004700000ab987654321000010446)
private theorem source28 : table11.word 28 = 0x7002919e0499b3 := by decide +kernel
private theorem verified28 : checkLocalExtensions 11 26 0x7002919e0499b3 targets28 witnesses28 = true := by
  decide +kernel
private theorem indices28 : checkTargetIndices table12 targets28 [2, 7] = true := by
  decide +kernel
private theorem accepts28 : LocalRowAccepted (table11.word 28) :=
  acceptLocalRow source28 verified28 indices28

private def targets29 : Array ℕ := #[0x3422842919e0499b3]
private def witnesses29 : ℕ × ℕ := (1, 0x7653ba98240100000780)
private theorem source29 : table11.word 29 = 0x8c3119e0499b3 := by decide +kernel
private theorem verified29 : checkLocalExtensions 11 26 0x8c3119e0499b3 targets29 witnesses29 = true := by
  decide +kernel
private theorem indices29 : checkTargetIndices table12 targets29 [12] = true := by
  decide +kernel
private theorem accepts29 : LocalRowAccepted (table11.word 29) :=
  acceptLocalRow source29 verified29 indices29

private def targets30 : Array ℕ := #[0x3c00e03119e0499b3]
private def witnesses30 : ℕ × ℕ := (1, 0xba987654321000000780)
private theorem source30 : table11.word 30 = 0xe03119e0499b3 := by decide +kernel
private theorem verified30 : checkLocalExtensions 11 26 0xe03119e0499b3 targets30 witnesses30 = true := by
  decide +kernel
private theorem indices30 : checkTargetIndices table12 targets30 [14] = true := by
  decide +kernel
private theorem accepts30 : LocalRowAccepted (table11.word 30) :=
  acceptLocalRow source30 verified30 indices30

private def targets31 : Array ℕ := #[]
private def witnesses31 : ℕ × ℕ := (0, 0x0)
private theorem source31 : table11.word 31 = 0x20c3119e0499b3 := by decide +kernel
private theorem verified31 : checkLocalExtensions 11 26 0x20c3119e0499b3 targets31 witnesses31 = true := by
  decide +kernel
private theorem indices31 : checkTargetIndices table12 targets31 [] = true := by
  decide +kernel
private theorem accepts31 : LocalRowAccepted (table11.word 31) :=
  acceptLocalRow source31 verified31 indices31

private def targets32 : Array ℕ := #[0x3422843119e0499b3, 0x3442843119e0499b3]
private def witnesses32 : ℕ × ℕ := (2, 0xba9876543210000106880000ba987654321000000684)
private theorem source32 : table11.word 32 = 0x2843119e0499b3 := by decide +kernel
private theorem verified32 : checkLocalExtensions 11 26 0x2843119e0499b3 targets32 witnesses32 = true := by
  decide +kernel
private theorem indices32 : checkTargetIndices table12 targets32 [15, 18] = true := by
  decide +kernel
private theorem accepts32 : LocalRowAccepted (table11.word 32) :=
  acceptLocalRow source32 verified32 indices32

private def targets33 : Array ℕ := #[0xa37085229e049b13, 0x3442843119e0499b3]
private def witnesses33 : ℕ × ℕ := (3, 0x2764b39a85010000068800006371a8b509240001068400006372a8b5091400010682)
private theorem source33 : table11.word 33 = 0x2c03119e0499b3 := by decide +kernel
private theorem verified33 : checkLocalExtensions 11 26 0x2c03119e0499b3 targets33 witnesses33 = true := by
  decide +kernel
private theorem indices33 : checkTargetIndices table12 targets33 [0, 18] = true := by
  decide +kernel
private theorem accepts33 : LocalRowAccepted (table11.word 33) :=
  acceptLocalRow source33 verified33 indices33

private def targets34 : Array ℕ := #[0x3223043119e0499b3]
private def witnesses34 : ℕ × ℕ := (1, 0xba987654321000000644)
private theorem source34 : table11.word 34 = 0x3043119e0499b3 := by decide +kernel
private theorem verified34 : checkLocalExtensions 11 26 0x3043119e0499b3 targets34 witnesses34 = true := by
  decide +kernel
private theorem indices34 : checkTargetIndices table12 targets34 [16] = true := by
  decide +kernel
private theorem accepts34 : LocalRowAccepted (table11.word 34) :=
  acceptLocalRow source34 verified34 indices34

private def targets35 : Array ℕ := #[]
private def witnesses35 : ℕ × ℕ := (0, 0x0)
private theorem source35 : table11.word 35 = 0x6043119e0499b3 := by decide +kernel
private theorem verified35 : checkLocalExtensions 11 26 0x6043119e0499b3 targets35 witnesses35 = true := by
  decide +kernel
private theorem indices35 : checkTargetIndices table12 targets35 [] = true := by
  decide +kernel
private theorem accepts35 : LocalRowAccepted (table11.word 35) :=
  acceptLocalRow source35 verified35 indices35

theorem localBlock2 (i : ℕ) (hi : 24 ≤ i ∧ i < 36) :
    LocalRowAccepted (table11.word i) := by
  by_cases h24 : i = 24
  · rw [h24]; exact accepts24
  by_cases h25 : i = 25
  · rw [h25]; exact accepts25
  by_cases h26 : i = 26
  · rw [h26]; exact accepts26
  by_cases h27 : i = 27
  · rw [h27]; exact accepts27
  by_cases h28 : i = 28
  · rw [h28]; exact accepts28
  by_cases h29 : i = 29
  · rw [h29]; exact accepts29
  by_cases h30 : i = 30
  · rw [h30]; exact accepts30
  by_cases h31 : i = 31
  · rw [h31]; exact accepts31
  by_cases h32 : i = 32
  · rw [h32]; exact accepts32
  by_cases h33 : i = 33
  · rw [h33]; exact accepts33
  by_cases h34 : i = 34
  · rw [h34]; exact accepts34
  rw [show i = 35 by omega]; exact accepts35
end Erdos23Residual25D12
