import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets0 : Array ℕ := #[0xa37085229e049b13]
private def witnesses0 : ℕ × ℕ := (11, 0xb384159026a7000004700000b20451783a69000004520000b195348670a2000004310000b76543291a08000004290000b6073841592a000003840000b51783a062940000028c0000b8a357124096000002890000b423756a8901000002290000b43291a60785000001860000b756a8920413000001520000ba987654321000000146)
private theorem source0 : table11.word 0 = 0x7085229e049b13 := by decide +kernel
private theorem verified0 : checkLocalExtensions 11 26 0x7085229e049b13 targets0 witnesses0 = true := by
  decide +kernel
private theorem indices0 : checkTargetIndices table12 targets0 [0] = true := by
  decide +kernel
private theorem accepts0 : LocalRowAccepted (table11.word 0) :=
  acceptLocalRow source0 verified0 indices0

private def targets1 : Array ℕ := #[0x34f026816d0a4873, 0x94f026816d0a4873, 0x1c0f026816d0a4873, 0x20b7026816d0a4873]
private def witnesses1 : ℕ × ℕ := (13, 0xba8904261537000304680000ba9876543210000304160000ba9876543210000203810000ba8901452367000102940000ba8902461357000102920000ba8904261537000102860000ba8704261539000002160000ba9076543218000001680000ba9873625140000101610000ba9875643120000101490000ba9876543210000101290000ba8904261537000000960000ba987654321000000069)
private theorem source1 : table11.word 1 = 0x7026816d0a4873 := by decide +kernel
private theorem verified1 : checkLocalExtensions 11 26 0x7026816d0a4873 targets1 witnesses1 = true := by
  decide +kernel
private theorem indices1 : checkTargetIndices table12 targets1 [1, 2, 3, 4] = true := by
  decide +kernel
private theorem accepts1 : LocalRowAccepted (table11.word 1) :=
  acceptLocalRow source1 verified1 indices1

private def targets2 : Array ℕ := #[]
private def witnesses2 : ℕ × ℕ := (0, 0x0)
private theorem source2 : table11.word 2 = 0x321919e0499b3 := by decide +kernel
private theorem verified2 : checkLocalExtensions 11 26 0x321919e0499b3 targets2 witnesses2 = true := by
  decide +kernel
private theorem indices2 : checkTargetIndices table12 targets2 [] = true := by
  decide +kernel
private theorem accepts2 : LocalRowAccepted (table11.word 2) :=
  acceptLocalRow source2 verified2 indices2

private def targets3 : Array ℕ := #[]
private def witnesses3 : ℕ × ℕ := (0, 0x0)
private theorem source3 : table11.word 3 = 0x521919e0499b3 := by decide +kernel
private theorem verified3 : checkLocalExtensions 11 26 0x521919e0499b3 targets3 witnesses3 = true := by
  decide +kernel
private theorem indices3 : checkTargetIndices table12 targets3 [] = true := by
  decide +kernel
private theorem accepts3 : LocalRowAccepted (table11.word 3) :=
  acceptLocalRow source3 verified3 indices3

private def targets4 : Array ℕ := #[]
private def witnesses4 : ℕ × ℕ := (0, 0x0)
private theorem source4 : table11.word 4 = 0x621919e0499b3 := by decide +kernel
private theorem verified4 : checkLocalExtensions 11 26 0x621919e0499b3 targets4 witnesses4 = true := by
  decide +kernel
private theorem indices4 : checkTargetIndices table12 targets4 [] = true := by
  decide +kernel
private theorem accepts4 : LocalRowAccepted (table11.word 4) :=
  acceptLocalRow source4 verified4 indices4

private def targets5 : Array ℕ := #[]
private def witnesses5 : ℕ × ℕ := (0, 0x0)
private theorem source5 : table11.word 5 = 0x8c1919e0499b3 := by decide +kernel
private theorem verified5 : checkLocalExtensions 11 26 0x8c1919e0499b3 targets5 witnesses5 = true := by
  decide +kernel
private theorem indices5 : checkTargetIndices table12 targets5 [] = true := by
  decide +kernel
private theorem accepts5 : LocalRowAccepted (table11.word 5) :=
  acceptLocalRow source5 verified5 indices5

private def targets6 : Array ℕ := #[0x3c00e01919e0499b3]
private def witnesses6 : ℕ × ℕ := (1, 0xba987654321000000780)
private theorem source6 : table11.word 6 = 0xe01919e0499b3 := by decide +kernel
private theorem verified6 : checkLocalExtensions 11 26 0xe01919e0499b3 targets6 witnesses6 = true := by
  decide +kernel
private theorem indices6 : checkTargetIndices table12 targets6 [5] = true := by
  decide +kernel
private theorem accepts6 : LocalRowAccepted (table11.word 6) :=
  acceptLocalRow source6 verified6 indices6

private def targets7 : Array ℕ := #[]
private def witnesses7 : ℕ × ℕ := (0, 0x0)
private theorem source7 : table11.word 7 = 0x10c1919e0499b3 := by decide +kernel
private theorem verified7 : checkLocalExtensions 11 26 0x10c1919e0499b3 targets7 witnesses7 = true := by
  decide +kernel
private theorem indices7 : checkTargetIndices table12 targets7 [] = true := by
  decide +kernel
private theorem accepts7 : LocalRowAccepted (table11.word 7) :=
  acceptLocalRow source7 verified7 indices7

private def targets8 : Array ℕ := #[]
private def witnesses8 : ℕ × ℕ := (0, 0x0)
private theorem source8 : table11.word 8 = 0x1121919e0499b3 := by decide +kernel
private theorem verified8 : checkLocalExtensions 11 26 0x1121919e0499b3 targets8 witnesses8 = true := by
  decide +kernel
private theorem indices8 : checkTargetIndices table12 targets8 [] = true := by
  decide +kernel
private theorem accepts8 : LocalRowAccepted (table11.word 8) :=
  acceptLocalRow source8 verified8 indices8

private def targets9 : Array ℕ := #[]
private def witnesses9 : ℕ × ℕ := (0, 0x0)
private theorem source9 : table11.word 9 = 0x20c1919e0499b3 := by decide +kernel
private theorem verified9 : checkLocalExtensions 11 26 0x20c1919e0499b3 targets9 witnesses9 = true := by
  decide +kernel
private theorem indices9 : checkTargetIndices table12 targets9 [] = true := by
  decide +kernel
private theorem accepts9 : LocalRowAccepted (table11.word 9) :=
  acceptLocalRow source9 verified9 indices9

private def targets10 : Array ℕ := #[]
private def witnesses10 : ℕ × ℕ := (0, 0x0)
private theorem source10 : table11.word 10 = 0x2841919e0499b3 := by decide +kernel
private theorem verified10 : checkLocalExtensions 11 26 0x2841919e0499b3 targets10 witnesses10 = true := by
  decide +kernel
private theorem indices10 : checkTargetIndices table12 targets10 [] = true := by
  decide +kernel
private theorem accepts10 : LocalRowAccepted (table11.word 10) :=
  acceptLocalRow source10 verified10 indices10

private def targets11 : Array ℕ := #[0x3412c01919e0499b3]
private def witnesses11 : ℕ × ℕ := (2, 0xba9876543120000006840000ba987654321000000682)
private theorem source11 : table11.word 11 = 0x2c01919e0499b3 := by decide +kernel
private theorem verified11 : checkLocalExtensions 11 26 0x2c01919e0499b3 targets11 witnesses11 = true := by
  decide +kernel
private theorem indices11 : checkTargetIndices table12 targets11 [6] = true := by
  decide +kernel
private theorem accepts11 : LocalRowAccepted (table11.word 11) :=
  acceptLocalRow source11 verified11 indices11

theorem localBlock0 (i : ℕ) (hi : 0 ≤ i ∧ i < 12) :
    LocalRowAccepted (table11.word i) := by
  by_cases h0 : i = 0
  · rw [h0]; exact accepts0
  by_cases h1 : i = 1
  · rw [h1]; exact accepts1
  by_cases h2 : i = 2
  · rw [h2]; exact accepts2
  by_cases h3 : i = 3
  · rw [h3]; exact accepts3
  by_cases h4 : i = 4
  · rw [h4]; exact accepts4
  by_cases h5 : i = 5
  · rw [h5]; exact accepts5
  by_cases h6 : i = 6
  · rw [h6]; exact accepts6
  by_cases h7 : i = 7
  · rw [h7]; exact accepts7
  by_cases h8 : i = 8
  · rw [h8]; exact accepts8
  by_cases h9 : i = 9
  · rw [h9]; exact accepts9
  by_cases h10 : i = 10
  · rw [h10]; exact accepts10
  rw [show i = 11 by omega]; exact accepts11
end Erdos23Residual25D12
