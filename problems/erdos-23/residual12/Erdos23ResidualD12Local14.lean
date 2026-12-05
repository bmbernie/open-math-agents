import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets156 : Array ℕ := #[]
private def witnesses156 : ℕ × ℕ := (0, 0x0)
private theorem source156 : table11.word 156 = 0x1228919c48a5b3 := by decide +kernel
private theorem verified156 : checkLocalExtensions 11 26 0x1228919c48a5b3 targets156 witnesses156 = true := by
  decide +kernel
private theorem indices156 : checkTargetIndices table12 targets156 [] = true := by
  decide +kernel
private theorem accepts156 : LocalRowAccepted (table11.word 156) :=
  acceptLocalRow source156 verified156 indices156

private def targets157 : Array ℕ := #[]
private def witnesses157 : ℕ × ℕ := (0, 0x0)
private theorem source157 : table11.word 157 = 0x1308919c48a5b3 := by decide +kernel
private theorem verified157 : checkLocalExtensions 11 26 0x1308919c48a5b3 targets157 witnesses157 = true := by
  decide +kernel
private theorem indices157 : checkTargetIndices table12 targets157 [] = true := by
  decide +kernel
private theorem accepts157 : LocalRowAccepted (table11.word 157) :=
  acceptLocalRow source157 verified157 indices157

private def targets158 : Array ℕ := #[0x3182848619e0499b3]
private def witnesses158 : ℕ × ℕ := (1, 0x4687ab21930500000660)
private theorem source158 : table11.word 158 = 0x20c8919c48a5b3 := by decide +kernel
private theorem verified158 : checkLocalExtensions 11 26 0x20c8919c48a5b3 targets158 witnesses158 = true := by
  decide +kernel
private theorem indices158 : checkTargetIndices table12 targets158 [23] = true := by
  decide +kernel
private theorem accepts158 : LocalRowAccepted (table11.word 158) :=
  acceptLocalRow source158 verified158 indices158

private def targets159 : Array ℕ := #[0x3183044619e0499b3]
private def witnesses159 : ℕ × ℕ := (1, 0x7654ba91830200000642)
private theorem source159 : table11.word 159 = 0x2488919c48a5b3 := by decide +kernel
private theorem verified159 : checkLocalExtensions 11 26 0x2488919c48a5b3 targets159 witnesses159 = true := by
  decide +kernel
private theorem indices159 : checkTargetIndices table12 targets159 [24] = true := by
  decide +kernel
private theorem accepts159 : LocalRowAccepted (table11.word 159) :=
  acceptLocalRow source159 verified159 indices159

private def targets160 : Array ℕ := #[0x3c00e03119e0499b3, 0x3182848619e0499b3]
private def witnesses160 : ℕ × ℕ := (2, 0x79165b30a8240000063000007694ba51830200010622)
private theorem source160 : table11.word 160 = 0x2888919c48a5b3 := by decide +kernel
private theorem verified160 : checkLocalExtensions 11 26 0x2888919c48a5b3 targets160 witnesses160 = true := by
  decide +kernel
private theorem indices160 : checkTargetIndices table12 targets160 [14, 23] = true := by
  decide +kernel
private theorem accepts160 : LocalRowAccepted (table11.word 160) :=
  acceptLocalRow source160 verified160 indices160

private def targets161 : Array ℕ := #[0x33020c9819c48a5b3]
private def witnesses161 : ℕ × ℕ := (1, 0xba987654321000000660)
private theorem source161 : table11.word 161 = 0x20c9819c48a5b3 := by decide +kernel
private theorem verified161 : checkLocalExtensions 11 26 0x20c9819c48a5b3 targets161 witnesses161 = true := by
  decide +kernel
private theorem indices161 : checkTargetIndices table12 targets161 [143] = true := by
  decide +kernel
private theorem accepts161 : LocalRowAccepted (table11.word 161) :=
  acceptLocalRow source161 verified161 indices161

private def targets162 : Array ℕ := #[0x3183094219e0499b3]
private def witnesses162 : ℕ × ℕ := (1, 0x7953ba61840200000642)
private theorem source162 : table11.word 162 = 0x2489819c48a5b3 := by decide +kernel
private theorem verified162 : checkLocalExtensions 11 26 0x2489819c48a5b3 targets162 witnesses162 = true := by
  decide +kernel
private theorem indices162 : checkTargetIndices table12 targets162 [65] = true := by
  decide +kernel
private theorem accepts162 : LocalRowAccepted (table11.word 162) :=
  acceptLocalRow source162 verified162 indices162

private def targets163 : Array ℕ := #[0x34f026816d0a4873, 0x33020c9819c48a5b3]
private def witnesses163 : ℕ × ℕ := (2, 0x1b8a24390657000005840000ab987654321000010506)
private theorem source163 : table11.word 163 = 0x4c09819c48a5b3 := by decide +kernel
private theorem verified163 : checkLocalExtensions 11 26 0x4c09819c48a5b3 targets163 witnesses163 = true := by
  decide +kernel
private theorem indices163 : checkTargetIndices table12 targets163 [1, 143] = true := by
  decide +kernel
private theorem accepts163 : LocalRowAccepted (table11.word 163) :=
  acceptLocalRow source163 verified163 indices163

private def targets164 : Array ℕ := #[]
private def witnesses164 : ℕ × ℕ := (0, 0x0)
private theorem source164 : table11.word 164 = 0x20d0619c48a5b3 := by decide +kernel
private theorem verified164 : checkLocalExtensions 11 26 0x20d0619c48a5b3 targets164 witnesses164 = true := by
  decide +kernel
private theorem indices164 : checkTargetIndices table12 targets164 [] = true := by
  decide +kernel
private theorem accepts164 : LocalRowAccepted (table11.word 164) :=
  acceptLocalRow source164 verified164 indices164

private def targets165 : Array ℕ := #[]
private def witnesses165 : ℕ × ℕ := (0, 0x0)
private theorem source165 : table11.word 165 = 0x2490619c48a5b3 := by decide +kernel
private theorem verified165 : checkLocalExtensions 11 26 0x2490619c48a5b3 targets165 witnesses165 = true := by
  decide +kernel
private theorem indices165 : checkTargetIndices table12 targets165 [] = true := by
  decide +kernel
private theorem accepts165 : LocalRowAccepted (table11.word 165) :=
  acceptLocalRow source165 verified165 indices165

private def targets166 : Array ℕ := #[]
private def witnesses166 : ℕ × ℕ := (0, 0x0)
private theorem source166 : table11.word 166 = 0x4130619c48a5b3 := by decide +kernel
private theorem verified166 : checkLocalExtensions 11 26 0x4130619c48a5b3 targets166 witnesses166 = true := by
  decide +kernel
private theorem indices166 : checkTargetIndices table12 targets166 [] = true := by
  decide +kernel
private theorem accepts166 : LocalRowAccepted (table11.word 166) :=
  acceptLocalRow source166 verified166 indices166

private def targets167 : Array ℕ := #[]
private def witnesses167 : ℕ × ℕ := (0, 0x0)
private theorem source167 : table11.word 167 = 0x4310619c48a5b3 := by decide +kernel
private theorem verified167 : checkLocalExtensions 11 26 0x4310619c48a5b3 targets167 witnesses167 = true := by
  decide +kernel
private theorem indices167 : checkTargetIndices table12 targets167 [] = true := by
  decide +kernel
private theorem accepts167 : LocalRowAccepted (table11.word 167) :=
  acceptLocalRow source167 verified167 indices167

theorem localBlock13 (i : ℕ) (hi : 156 ≤ i ∧ i < 168) :
    LocalRowAccepted (table11.word i) := by
  by_cases h156 : i = 156
  · rw [h156]; exact accepts156
  by_cases h157 : i = 157
  · rw [h157]; exact accepts157
  by_cases h158 : i = 158
  · rw [h158]; exact accepts158
  by_cases h159 : i = 159
  · rw [h159]; exact accepts159
  by_cases h160 : i = 160
  · rw [h160]; exact accepts160
  by_cases h161 : i = 161
  · rw [h161]; exact accepts161
  by_cases h162 : i = 162
  · rw [h162]; exact accepts162
  by_cases h163 : i = 163
  · rw [h163]; exact accepts163
  by_cases h164 : i = 164
  · rw [h164]; exact accepts164
  by_cases h165 : i = 165
  · rw [h165]; exact accepts165
  by_cases h166 : i = 166
  · rw [h166]; exact accepts166
  rw [show i = 167 by omega]; exact accepts167
end Erdos23Residual25D12
