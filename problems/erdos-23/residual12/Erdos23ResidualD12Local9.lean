import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets96 : Array ℕ := #[0xa37085229e049b13, 0x3422842919e0499b3, 0x3422843119e0499b3, 0x3422847019e0499b3]
private def witnesses96 : ℕ × ℕ := (5, 0x3b58a2974610000005600000a9b876543210000304700000a9b876540213000204380000a9b876543210000204310000a9b87654321000010429)
private theorem source96 : table11.word 96 = 0x5094219e0499b3 := by decide +kernel
private theorem verified96 : checkLocalExtensions 11 26 0x5094219e0499b3 targets96 witnesses96 = true := by
  decide +kernel
private theorem indices96 : checkTargetIndices table12 targets96 [0, 12, 15, 28] = true := by
  decide +kernel
private theorem accepts96 : LocalRowAccepted (table11.word 96) :=
  acceptLocalRow source96 verified96 indices96

private def targets97 : Array ℕ := #[0x3422842919e0499b3, 0x3223043119e0499b3]
private def witnesses97 : ℕ × ℕ := (3, 0x95b276a4081300010618000095b276a43810000106110000592b764a318000000609)
private theorem source97 : table11.word 97 = 0x3056019e0499b3 := by decide +kernel
private theorem verified97 : checkLocalExtensions 11 26 0x3056019e0499b3 targets97 witnesses97 = true := by
  decide +kernel
private theorem indices97 : checkTargetIndices table12 targets97 [12, 16] = true := by
  decide +kernel
private theorem accepts97 : LocalRowAccepted (table11.word 97) :=
  acceptLocalRow source97 verified97 indices97

private def targets98 : Array ℕ := #[0xa37085229e049b13, 0x3412c01919e0499b3, 0x3412c02919e0499b3, 0x3442843119e0499b3, 0x3422847019e0499b3, 0x340ac07019e0499b3]
private def witnesses98 : ℕ × ℕ := (7, 0x472a1530b8690004056000007a4b59126308000305440000529374a61b08000305420000a7b495682301000105060000a9b876543210000504700000a7b4956823010002044600002673958ab04100000438)
private theorem source98 : table11.word 98 = 0x5036019e0499b3 := by decide +kernel
private theorem verified98 : checkLocalExtensions 11 26 0x5036019e0499b3 targets98 witnesses98 = true := by
  decide +kernel
private theorem indices98 : checkTargetIndices table12 targets98 [0, 6, 13, 18, 28, 29] = true := by
  decide +kernel
private theorem accepts98 : LocalRowAccepted (table11.word 98) :=
  acceptLocalRow source98 verified98 indices98

private def targets99 : Array ℕ := #[0x34f026816d0a4873]
private def witnesses99 : ℕ × ℕ := (1, 0x463b082a195700000660)
private theorem source99 : table11.word 99 = 0x3098219e0499b3 := by decide +kernel
private theorem verified99 : checkLocalExtensions 11 26 0x3098219e0499b3 targets99 witnesses99 = true := by
  decide +kernel
private theorem indices99 : checkTargetIndices table12 targets99 [1] = true := by
  decide +kernel
private theorem accepts99 : LocalRowAccepted (table11.word 99) :=
  acceptLocalRow source99 verified99 indices99

private def targets100 : Array ℕ := #[0x310b044619e0499b3, 0x310b094219e0499b3]
private def witnesses100 : ℕ × ℕ := (3, 0xa9b876543120000105440000a5b276943810000005420000a9b87654321000000446)
private theorem source100 : table11.word 100 = 0x4438219e0499b3 := by decide +kernel
private theorem verified100 : checkLocalExtensions 11 26 0x4438219e0499b3 targets100 witnesses100 = true := by
  decide +kernel
private theorem indices100 : checkTargetIndices table12 targets100 [22, 64] = true := by
  decide +kernel
private theorem accepts100 : LocalRowAccepted (table11.word 100) :=
  acceptLocalRow source100 verified100 indices100

private def targets101 : Array ℕ := #[0x3183044619e0499b3, 0x3183094219e0499b3]
private def witnesses101 : ℕ × ℕ := (3, 0xa9b876543120000105440000a5b276943810000005420000a9b87654321000000446)
private theorem source101 : table11.word 101 = 0x4618219e0499b3 := by decide +kernel
private theorem verified101 : checkLocalExtensions 11 26 0x4618219e0499b3 targets101 witnesses101 = true := by
  decide +kernel
private theorem indices101 : checkTargetIndices table12 targets101 [24, 65] = true := by
  decide +kernel
private theorem accepts101 : LocalRowAccepted (table11.word 101) :=
  acceptLocalRow source101 verified101 indices101

private def targets102 : Array ℕ := #[0x34f026816d0a4873, 0x3412c01919e0499b3, 0x3c00e03119e0499b3, 0x3303048919e0499b3, 0x3303050619e0499b3]
private def witnesses102 : ℕ × ℕ := (6, 0x463a082b195700000584000023450681ab97000205820000a9b876543210000405060000a9b87654321000030489000083490621ab570002048600009a8b7654321000010419)
private theorem source102 : table11.word 102 = 0x4c18219e0499b3 := by decide +kernel
private theorem verified102 : checkLocalExtensions 11 26 0x4c18219e0499b3 targets102 witnesses102 = true := by
  decide +kernel
private theorem indices102 : checkTargetIndices table12 targets102 [1, 6, 14, 62, 63] = true := by
  decide +kernel
private theorem accepts102 : LocalRowAccepted (table11.word 102) :=
  acceptLocalRow source102 verified102 indices102

private def targets103 : Array ℕ := #[]
private def witnesses103 : ℕ × ℕ := (0, 0x0)
private theorem source103 : table11.word 103 = 0x8c4646e0499b3 := by decide +kernel
private theorem verified103 : checkLocalExtensions 11 26 0x8c4646e0499b3 targets103 witnesses103 = true := by
  decide +kernel
private theorem indices103 : checkTargetIndices table12 targets103 [] = true := by
  decide +kernel
private theorem accepts103 : LocalRowAccepted (table11.word 103) :=
  acceptLocalRow source103 verified103 indices103

private def targets104 : Array ℕ := #[]
private def witnesses104 : ℕ × ℕ := (0, 0x0)
private theorem source104 : table11.word 104 = 0xe04646e0499b3 := by decide +kernel
private theorem verified104 : checkLocalExtensions 11 26 0xe04646e0499b3 targets104 witnesses104 = true := by
  decide +kernel
private theorem indices104 : checkTargetIndices table12 targets104 [] = true := by
  decide +kernel
private theorem accepts104 : LocalRowAccepted (table11.word 104) :=
  acceptLocalRow source104 verified104 indices104

private def targets105 : Array ℕ := #[]
private def witnesses105 : ℕ × ℕ := (0, 0x0)
private theorem source105 : table11.word 105 = 0x10c4646e0499b3 := by decide +kernel
private theorem verified105 : checkLocalExtensions 11 26 0x10c4646e0499b3 targets105 witnesses105 = true := by
  decide +kernel
private theorem indices105 : checkTargetIndices table12 targets105 [] = true := by
  decide +kernel
private theorem accepts105 : LocalRowAccepted (table11.word 105) :=
  acceptLocalRow source105 verified105 indices105

private def targets106 : Array ℕ := #[]
private def witnesses106 : ℕ × ℕ := (0, 0x0)
private theorem source106 : table11.word 106 = 0x2124646e0499b3 := by decide +kernel
private theorem verified106 : checkLocalExtensions 11 26 0x2124646e0499b3 targets106 witnesses106 = true := by
  decide +kernel
private theorem indices106 : checkTargetIndices table12 targets106 [] = true := by
  decide +kernel
private theorem accepts106 : LocalRowAccepted (table11.word 106) :=
  acceptLocalRow source106 verified106 indices106

private def targets107 : Array ℕ := #[]
private def witnesses107 : ℕ × ℕ := (0, 0x0)
private theorem source107 : table11.word 107 = 0xe07046e0499b3 := by decide +kernel
private theorem verified107 : checkLocalExtensions 11 26 0xe07046e0499b3 targets107 witnesses107 = true := by
  decide +kernel
private theorem indices107 : checkTargetIndices table12 targets107 [] = true := by
  decide +kernel
private theorem accepts107 : LocalRowAccepted (table11.word 107) :=
  acceptLocalRow source107 verified107 indices107

theorem localBlock8 (i : ℕ) (hi : 96 ≤ i ∧ i < 108) :
    LocalRowAccepted (table11.word i) := by
  by_cases h96 : i = 96
  · rw [h96]; exact accepts96
  by_cases h97 : i = 97
  · rw [h97]; exact accepts97
  by_cases h98 : i = 98
  · rw [h98]; exact accepts98
  by_cases h99 : i = 99
  · rw [h99]; exact accepts99
  by_cases h100 : i = 100
  · rw [h100]; exact accepts100
  by_cases h101 : i = 101
  · rw [h101]; exact accepts101
  by_cases h102 : i = 102
  · rw [h102]; exact accepts102
  by_cases h103 : i = 103
  · rw [h103]; exact accepts103
  by_cases h104 : i = 104
  · rw [h104]; exact accepts104
  by_cases h105 : i = 105
  · rw [h105]; exact accepts105
  by_cases h106 : i = 106
  · rw [h106]; exact accepts106
  rw [show i = 107 by omega]; exact accepts107
end Erdos23Residual25D12
