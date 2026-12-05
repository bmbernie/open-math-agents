import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets84 : Array ℕ := #[]
private def witnesses84 : ℕ × ℕ := (0, 0x0)
private theorem source84 : table11.word 84 = 0x4610619e0499b3 := by decide +kernel
private theorem verified84 : checkLocalExtensions 11 26 0x4610619e0499b3 targets84 witnesses84 = true := by
  decide +kernel
private theorem indices84 : checkTargetIndices table12 targets84 [] = true := by
  decide +kernel
private theorem accepts84 : LocalRowAccepted (table11.word 84) :=
  acceptLocalRow source84 verified84 indices84

private def targets85 : Array ℕ := #[]
private def witnesses85 : ℕ × ℕ := (0, 0x0)
private theorem source85 : table11.word 85 = 0x4a10619e0499b3 := by decide +kernel
private theorem verified85 : checkLocalExtensions 11 26 0x4a10619e0499b3 targets85 witnesses85 = true := by
  decide +kernel
private theorem indices85 : checkTargetIndices table12 targets85 [] = true := by
  decide +kernel
private theorem accepts85 : LocalRowAccepted (table11.word 85) :=
  acceptLocalRow source85 verified85 indices85

private def targets86 : Array ℕ := #[0x3a01122919e0499b3, 0x33020c8919e0499b3, 0x3303050619e0499b3]
private def witnesses86 : ℕ × ℕ := (4, 0xab9876543120000205840000ab9876543210000205820000a9b876543210000104890000839460a72b5100000486)
private theorem source86 : table11.word 86 = 0x4c10619e0499b3 := by decide +kernel
private theorem verified86 : checkLocalExtensions 11 26 0x4c10619e0499b3 targets86 witnesses86 = true := by
  decide +kernel
private theorem indices86 : checkTargetIndices table12 targets86 [11, 61, 63] = true := by
  decide +kernel
private theorem accepts86 : LocalRowAccepted (table11.word 86) :=
  acceptLocalRow source86 verified86 indices86

private def targets87 : Array ℕ := #[0x3412c01919e0499b3, 0x340a0c7019e0499b3]
private def witnesses87 : ℕ × ℕ := (2, 0xa794b5682301000005600000a9b87654321000010470)
private theorem source87 : table11.word 87 = 0x5030619e0499b3 := by decide +kernel
private theorem verified87 : checkLocalExtensions 11 26 0x5030619e0499b3 targets87 witnesses87 = true := by
  decide +kernel
private theorem indices87 : checkTargetIndices table12 targets87 [6, 26] = true := by
  decide +kernel
private theorem accepts87 : LocalRowAccepted (table11.word 87) :=
  acceptLocalRow source87 verified87 indices87

private def targets88 : Array ℕ := #[]
private def witnesses88 : ℕ × ℕ := (0, 0x0)
private theorem source88 : table11.word 88 = 0x2854219e0499b3 := by decide +kernel
private theorem verified88 : checkLocalExtensions 11 26 0x2854219e0499b3 targets88 witnesses88 = true := by
  decide +kernel
private theorem indices88 : checkTargetIndices table12 targets88 [] = true := by
  decide +kernel
private theorem accepts88 : LocalRowAccepted (table11.word 88) :=
  acceptLocalRow source88 verified88 indices88

private def targets89 : Array ℕ := #[]
private def witnesses89 : ℕ × ℕ := (0, 0x0)
private theorem source89 : table11.word 89 = 0x2894219e0499b3 := by decide +kernel
private theorem verified89 : checkLocalExtensions 11 26 0x2894219e0499b3 targets89 witnesses89 = true := by
  decide +kernel
private theorem indices89 : checkTargetIndices table12 targets89 [] = true := by
  decide +kernel
private theorem accepts89 : LocalRowAccepted (table11.word 89) :=
  acceptLocalRow source89 verified89 indices89

private def targets90 : Array ℕ := #[0x310b094219e0499b3, 0x3183094219e0499b3]
private def witnesses90 : ℕ × ℕ := (3, 0xba9876543210000106300000ba9876540213000006280000ba987654321000000621)
private theorem source90 : table11.word 90 = 0x3094219e0499b3 := by decide +kernel
private theorem verified90 : checkLocalExtensions 11 26 0x3094219e0499b3 targets90 witnesses90 = true := by
  decide +kernel
private theorem indices90 : checkTargetIndices table12 targets90 [64, 65] = true := by
  decide +kernel
private theorem accepts90 : LocalRowAccepted (table11.word 90) :=
  acceptLocalRow source90 verified90 indices90

private def targets91 : Array ℕ := #[]
private def witnesses91 : ℕ × ℕ := (0, 0x0)
private theorem source91 : table11.word 91 = 0x4134219e0499b3 := by decide +kernel
private theorem verified91 : checkLocalExtensions 11 26 0x4134219e0499b3 targets91 witnesses91 = true := by
  decide +kernel
private theorem indices91 : checkTargetIndices table12 targets91 [] = true := by
  decide +kernel
private theorem accepts91 : LocalRowAccepted (table11.word 91) :=
  acceptLocalRow source91 verified91 indices91

private def targets92 : Array ℕ := #[]
private def witnesses92 : ℕ × ℕ := (0, 0x0)
private theorem source92 : table11.word 92 = 0x4234219e0499b3 := by decide +kernel
private theorem verified92 : checkLocalExtensions 11 26 0x4234219e0499b3 targets92 witnesses92 = true := by
  decide +kernel
private theorem indices92 : checkTargetIndices table12 targets92 [] = true := by
  decide +kernel
private theorem accepts92 : LocalRowAccepted (table11.word 92) :=
  acceptLocalRow source92 verified92 indices92

private def targets93 : Array ℕ := #[0x310b044619e0499b3, 0x3183044619e0499b3, 0x310b094219e0499b3]
private def witnesses93 : ℕ × ℕ := (3, 0xab9876543210000205840000a59276b43810000005820000894a6730b21500010486)
private theorem source93 : table11.word 93 = 0x4434219e0499b3 := by decide +kernel
private theorem verified93 : checkLocalExtensions 11 26 0x4434219e0499b3 targets93 witnesses93 = true := by
  decide +kernel
private theorem indices93 : checkTargetIndices table12 targets93 [22, 24, 64] = true := by
  decide +kernel
private theorem accepts93 : LocalRowAccepted (table11.word 93) :=
  acceptLocalRow source93 verified93 indices93

private def targets94 : Array ℕ := #[0x3412c02919e0499b3, 0x3182848619e0499b3, 0x3183044619e0499b3, 0x3183094219e0499b3]
private def witnesses94 : ℕ × ℕ := (4, 0xab9876543210000305840000a59276b438100002058200005726ab493810000004890000a9b87654321000010486)
private theorem source94 : table11.word 94 = 0x4614219e0499b3 := by decide +kernel
private theorem verified94 : checkLocalExtensions 11 26 0x4614219e0499b3 targets94 witnesses94 = true := by
  decide +kernel
private theorem indices94 : checkTargetIndices table12 targets94 [13, 23, 24, 65] = true := by
  decide +kernel
private theorem accepts94 : LocalRowAccepted (table11.word 94) :=
  acceptLocalRow source94 verified94 indices94

private def targets95 : Array ℕ := #[0x3442843119e0499b3, 0x340a847019e0499b3]
private def witnesses95 : ℕ × ℕ := (3, 0x52b374a61908000005600000a9b876543210000104700000a9b87654021300000438)
private theorem source95 : table11.word 95 = 0x5034219e0499b3 := by decide +kernel
private theorem verified95 : checkLocalExtensions 11 26 0x5034219e0499b3 targets95 witnesses95 = true := by
  decide +kernel
private theorem indices95 : checkTargetIndices table12 targets95 [18, 27] = true := by
  decide +kernel
private theorem accepts95 : LocalRowAccepted (table11.word 95) :=
  acceptLocalRow source95 verified95 indices95

theorem localBlock7 (i : ℕ) (hi : 84 ≤ i ∧ i < 96) :
    LocalRowAccepted (table11.word i) := by
  by_cases h84 : i = 84
  · rw [h84]; exact accepts84
  by_cases h85 : i = 85
  · rw [h85]; exact accepts85
  by_cases h86 : i = 86
  · rw [h86]; exact accepts86
  by_cases h87 : i = 87
  · rw [h87]; exact accepts87
  by_cases h88 : i = 88
  · rw [h88]; exact accepts88
  by_cases h89 : i = 89
  · rw [h89]; exact accepts89
  by_cases h90 : i = 90
  · rw [h90]; exact accepts90
  by_cases h91 : i = 91
  · rw [h91]; exact accepts91
  by_cases h92 : i = 92
  · rw [h92]; exact accepts92
  by_cases h93 : i = 93
  · rw [h93]; exact accepts93
  by_cases h94 : i = 94
  · rw [h94]; exact accepts94
  rw [show i = 95 by omega]; exact accepts95
end Erdos23Residual25D12
