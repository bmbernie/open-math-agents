import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets132 : Array ℕ := #[]
private def witnesses132 : ℕ × ℕ := (0, 0x0)
private theorem source132 : table11.word 132 = 0x1121919c48a5b3 := by decide +kernel
private theorem verified132 : checkLocalExtensions 11 26 0x1121919c48a5b3 targets132 witnesses132 = true := by
  decide +kernel
private theorem indices132 : checkTargetIndices table12 targets132 [] = true := by
  decide +kernel
private theorem accepts132 : LocalRowAccepted (table11.word 132) :=
  acceptLocalRow source132 verified132 indices132

private def targets133 : Array ℕ := #[]
private def witnesses133 : ℕ × ℕ := (0, 0x0)
private theorem source133 : table11.word 133 = 0x1301919c48a5b3 := by decide +kernel
private theorem verified133 : checkLocalExtensions 11 26 0x1301919c48a5b3 targets133 witnesses133 = true := by
  decide +kernel
private theorem indices133 : checkTargetIndices table12 targets133 [] = true := by
  decide +kernel
private theorem accepts133 : LocalRowAccepted (table11.word 133) :=
  acceptLocalRow source133 verified133 indices133

private def targets134 : Array ℕ := #[]
private def witnesses134 : ℕ × ℕ := (0, 0x0)
private theorem source134 : table11.word 134 = 0x20c1919c48a5b3 := by decide +kernel
private theorem verified134 : checkLocalExtensions 11 26 0x20c1919c48a5b3 targets134 witnesses134 = true := by
  decide +kernel
private theorem indices134 : checkTargetIndices table12 targets134 [] = true := by
  decide +kernel
private theorem accepts134 : LocalRowAccepted (table11.word 134) :=
  acceptLocalRow source134 verified134 indices134

private def targets135 : Array ℕ := #[]
private def witnesses135 : ℕ × ℕ := (0, 0x0)
private theorem source135 : table11.word 135 = 0x2481919c48a5b3 := by decide +kernel
private theorem verified135 : checkLocalExtensions 11 26 0x2481919c48a5b3 targets135 witnesses135 = true := by
  decide +kernel
private theorem indices135 : checkTargetIndices table12 targets135 [] = true := by
  decide +kernel
private theorem accepts135 : LocalRowAccepted (table11.word 135) :=
  acceptLocalRow source135 verified135 indices135

private def targets136 : Array ℕ := #[]
private def witnesses136 : ℕ × ℕ := (0, 0x0)
private theorem source136 : table11.word 136 = 0x6081919c48a5b3 := by decide +kernel
private theorem verified136 : checkLocalExtensions 11 26 0x6081919c48a5b3 targets136 witnesses136 = true := by
  decide +kernel
private theorem indices136 : checkTargetIndices table12 targets136 [] = true := by
  decide +kernel
private theorem accepts136 : LocalRowAccepted (table11.word 136) :=
  acceptLocalRow source136 verified136 indices136

private def targets137 : Array ℕ := #[0x310b044619e0499b3]
private def witnesses137 : ℕ × ℕ := (1, 0x6745b8a9321000000780)
private theorem source137 : table11.word 137 = 0x8c2619c48a5b3 := by decide +kernel
private theorem verified137 : checkLocalExtensions 11 26 0x8c2619c48a5b3 targets137 witnesses137 = true := by
  decide +kernel
private theorem indices137 : checkTargetIndices table12 targets137 [22] = true := by
  decide +kernel
private theorem accepts137 : LocalRowAccepted (table11.word 137) :=
  acceptLocalRow source137 verified137 indices137

private def targets138 : Array ℕ := #[0x3183044619e0499b3]
private def witnesses138 : ℕ × ℕ := (1, 0x24968b30a51700000780)
private theorem source138 : table11.word 138 = 0xc42619c48a5b3 := by decide +kernel
private theorem verified138 : checkLocalExtensions 11 26 0xc42619c48a5b3 targets138 witnesses138 = true := by
  decide +kernel
private theorem indices138 : checkTargetIndices table12 targets138 [24] = true := by
  decide +kernel
private theorem accepts138 : LocalRowAccepted (table11.word 138) :=
  acceptLocalRow source138 verified138 indices138

private def targets139 : Array ℕ := #[0x310b094219e0499b3]
private def witnesses139 : ℕ × ℕ := (1, 0x6a42b879351000000780)
private theorem source139 : table11.word 139 = 0xc82619c48a5b3 := by decide +kernel
private theorem verified139 : checkLocalExtensions 11 26 0xc82619c48a5b3 targets139 witnesses139 = true := by
  decide +kernel
private theorem indices139 : checkTargetIndices table12 targets139 [64] = true := by
  decide +kernel
private theorem accepts139 : LocalRowAccepted (table11.word 139) :=
  acceptLocalRow source139 verified139 indices139

private def targets140 : Array ℕ := #[]
private def witnesses140 : ℕ × ℕ := (0, 0x0)
private theorem source140 : table11.word 140 = 0x20c2619c48a5b3 := by decide +kernel
private theorem verified140 : checkLocalExtensions 11 26 0x20c2619c48a5b3 targets140 witnesses140 = true := by
  decide +kernel
private theorem indices140 : checkTargetIndices table12 targets140 [] = true := by
  decide +kernel
private theorem accepts140 : LocalRowAccepted (table11.word 140) :=
  acceptLocalRow source140 verified140 indices140

private def targets141 : Array ℕ := #[]
private def witnesses141 : ℕ × ℕ := (0, 0x0)
private theorem source141 : table11.word 141 = 0x2442619c48a5b3 := by decide +kernel
private theorem verified141 : checkLocalExtensions 11 26 0x2442619c48a5b3 targets141 witnesses141 = true := by
  decide +kernel
private theorem indices141 : checkTargetIndices table12 targets141 [] = true := by
  decide +kernel
private theorem accepts141 : LocalRowAccepted (table11.word 141) :=
  acceptLocalRow source141 verified141 indices141

private def targets142 : Array ℕ := #[]
private def witnesses142 : ℕ × ℕ := (0, 0x0)
private theorem source142 : table11.word 142 = 0x2482619c48a5b3 := by decide +kernel
private theorem verified142 : checkLocalExtensions 11 26 0x2482619c48a5b3 targets142 witnesses142 = true := by
  decide +kernel
private theorem indices142 : checkTargetIndices table12 targets142 [] = true := by
  decide +kernel
private theorem accepts142 : LocalRowAccepted (table11.word 142) :=
  acceptLocalRow source142 verified142 indices142

private def targets143 : Array ℕ := #[0x340a842619c48a5b3, 0x3442842619c48a5b3]
private def witnesses143 : ℕ × ℕ := (3, 0xb9a275634810000106900000ba9876543210000106880000ba987654321000000681)
private theorem source143 : table11.word 143 = 0x2842619c48a5b3 := by decide +kernel
private theorem verified143 : checkLocalExtensions 11 26 0x2842619c48a5b3 targets143 witnesses143 = true := by
  decide +kernel
private theorem indices143 : checkTargetIndices table12 targets143 [132, 134] = true := by
  decide +kernel
private theorem accepts143 : LocalRowAccepted (table11.word 143) :=
  acceptLocalRow source143 verified143 indices143

theorem localBlock11 (i : ℕ) (hi : 132 ≤ i ∧ i < 144) :
    LocalRowAccepted (table11.word i) := by
  by_cases h132 : i = 132
  · rw [h132]; exact accepts132
  by_cases h133 : i = 133
  · rw [h133]; exact accepts133
  by_cases h134 : i = 134
  · rw [h134]; exact accepts134
  by_cases h135 : i = 135
  · rw [h135]; exact accepts135
  by_cases h136 : i = 136
  · rw [h136]; exact accepts136
  by_cases h137 : i = 137
  · rw [h137]; exact accepts137
  by_cases h138 : i = 138
  · rw [h138]; exact accepts138
  by_cases h139 : i = 139
  · rw [h139]; exact accepts139
  by_cases h140 : i = 140
  · rw [h140]; exact accepts140
  by_cases h141 : i = 141
  · rw [h141]; exact accepts141
  by_cases h142 : i = 142
  · rw [h142]; exact accepts142
  rw [show i = 143 by omega]; exact accepts143
end Erdos23Residual25D12
