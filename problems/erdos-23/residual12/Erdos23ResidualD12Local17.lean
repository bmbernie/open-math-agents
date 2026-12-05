import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets192 : Array ℕ := #[0x39018219c10c365b3, 0x39019019c10c365b3]
private def witnesses192 : ℕ × ℕ := (3, 0xab9876534210000104d00000ab9876543210000104c80000ab9876543210000004c1)
private theorem source192 : table11.word 192 = 0x64019c10c365b3 := by decide +kernel
private theorem verified192 : checkLocalExtensions 11 26 0x64019c10c365b3 targets192 witnesses192 = true := by
  decide +kernel
private theorem indices192 : checkTargetIndices table12 targets192 [145, 150] = true := by
  decide +kernel
private theorem accepts192 : LocalRowAccepted (table11.word 192) :=
  acceptLocalRow source192 verified192 indices192

private def targets193 : Array ℕ := #[]
private def witnesses193 : ℕ × ℕ := (0, 0x0)
private theorem source193 : table11.word 193 = 0x4c26c10c365b3 := by decide +kernel
private theorem verified193 : checkLocalExtensions 11 26 0x4c26c10c365b3 targets193 witnesses193 = true := by
  decide +kernel
private theorem indices193 : checkTargetIndices table12 targets193 [] = true := by
  decide +kernel
private theorem accepts193 : LocalRowAccepted (table11.word 193) :=
  acceptLocalRow source193 verified193 indices193

private def targets194 : Array ℕ := #[]
private def witnesses194 : ℕ × ℕ := (0, 0x0)
private theorem source194 : table11.word 194 = 0x9226c10c365b3 := by decide +kernel
private theorem verified194 : checkLocalExtensions 11 26 0x9226c10c365b3 targets194 witnesses194 = true := by
  decide +kernel
private theorem indices194 : checkTargetIndices table12 targets194 [] = true := by
  decide +kernel
private theorem accepts194 : LocalRowAccepted (table11.word 194) :=
  acceptLocalRow source194 verified194 indices194

private def targets195 : Array ℕ := #[]
private def witnesses195 : ℕ × ℕ := (0, 0x0)
private theorem source195 : table11.word 195 = 0xb026c10c365b3 := by decide +kernel
private theorem verified195 : checkLocalExtensions 11 26 0xb026c10c365b3 targets195 witnesses195 = true := by
  decide +kernel
private theorem indices195 : checkTargetIndices table12 targets195 [] = true := by
  decide +kernel
private theorem accepts195 : LocalRowAccepted (table11.word 195) :=
  acceptLocalRow source195 verified195 indices195

private def targets196 : Array ℕ := #[0x3a01122919e0499b3]
private def witnesses196 : ℕ × ℕ := (1, 0x5930b4a8276100000710)
private theorem source196 : table11.word 196 = 0x19026c10c365b3 := by decide +kernel
private theorem verified196 : checkLocalExtensions 11 26 0x19026c10c365b3 targets196 witnesses196 = true := by
  decide +kernel
private theorem indices196 : checkTargetIndices table12 targets196 [11] = true := by
  decide +kernel
private theorem accepts196 : LocalRowAccepted (table11.word 196) :=
  acceptLocalRow source196 verified196 indices196

private def targets197 : Array ℕ := #[]
private def witnesses197 : ℕ × ℕ := (0, 0x0)
private theorem source197 : table11.word 197 = 0x20c26c10c365b3 := by decide +kernel
private theorem verified197 : checkLocalExtensions 11 26 0x20c26c10c365b3 targets197 witnesses197 = true := by
  decide +kernel
private theorem indices197 : checkTargetIndices table12 targets197 [] = true := by
  decide +kernel
private theorem accepts197 : LocalRowAccepted (table11.word 197) :=
  acceptLocalRow source197 verified197 indices197

private def targets198 : Array ℕ := #[]
private def witnesses198 : ℕ × ℕ := (0, 0x0)
private theorem source198 : table11.word 198 = 0x43026c10c365b3 := by decide +kernel
private theorem verified198 : checkLocalExtensions 11 26 0x43026c10c365b3 targets198 witnesses198 = true := by
  decide +kernel
private theorem indices198 : checkTargetIndices table12 targets198 [] = true := by
  decide +kernel
private theorem accepts198 : LocalRowAccepted (table11.word 198) :=
  acceptLocalRow source198 verified198 indices198

private def targets199 : Array ℕ := #[]
private def witnesses199 : ℕ × ℕ := (0, 0x0)
private theorem source199 : table11.word 199 = 0x9249c10c365b3 := by decide +kernel
private theorem verified199 : checkLocalExtensions 11 26 0x9249c10c365b3 targets199 witnesses199 = true := by
  decide +kernel
private theorem indices199 : checkTargetIndices table12 targets199 [] = true := by
  decide +kernel
private theorem accepts199 : LocalRowAccepted (table11.word 199) :=
  acceptLocalRow source199 verified199 indices199

private def targets200 : Array ℕ := #[]
private def witnesses200 : ℕ × ℕ := (0, 0x0)
private theorem source200 : table11.word 200 = 0xa249c10c365b3 := by decide +kernel
private theorem verified200 : checkLocalExtensions 11 26 0xa249c10c365b3 targets200 witnesses200 = true := by
  decide +kernel
private theorem indices200 : checkTargetIndices table12 targets200 [] = true := by
  decide +kernel
private theorem accepts200 : LocalRowAccepted (table11.word 200) :=
  acceptLocalRow source200 verified200 indices200

private def targets201 : Array ℕ := #[]
private def witnesses201 : ℕ × ℕ := (0, 0x0)
private theorem source201 : table11.word 201 = 0xb049c10c365b3 := by decide +kernel
private theorem verified201 : checkLocalExtensions 11 26 0xb049c10c365b3 targets201 witnesses201 = true := by
  decide +kernel
private theorem indices201 : checkTargetIndices table12 targets201 [] = true := by
  decide +kernel
private theorem accepts201 : LocalRowAccepted (table11.word 201) :=
  acceptLocalRow source201 verified201 indices201

private def targets202 : Array ℕ := #[0x3442892419c48a5b3]
private def witnesses202 : ℕ × ℕ := (1, 0xa742b856319000000720)
private theorem source202 : table11.word 202 = 0x13049c10c365b3 := by decide +kernel
private theorem verified202 : checkLocalExtensions 11 26 0x13049c10c365b3 targets202 witnesses202 = true := by
  decide +kernel
private theorem indices202 : checkTargetIndices table12 targets202 [146] = true := by
  decide +kernel
private theorem accepts202 : LocalRowAccepted (table11.word 202) :=
  acceptLocalRow source202 verified202 indices202

private def targets203 : Array ℕ := #[]
private def witnesses203 : ℕ × ℕ := (0, 0x0)
private theorem source203 : table11.word 203 = 0x40c49c10c365b3 := by decide +kernel
private theorem verified203 : checkLocalExtensions 11 26 0x40c49c10c365b3 targets203 witnesses203 = true := by
  decide +kernel
private theorem indices203 : checkTargetIndices table12 targets203 [] = true := by
  decide +kernel
private theorem accepts203 : LocalRowAccepted (table11.word 203) :=
  acceptLocalRow source203 verified203 indices203

theorem localBlock16 (i : ℕ) (hi : 192 ≤ i ∧ i < 204) :
    LocalRowAccepted (table11.word i) := by
  by_cases h192 : i = 192
  · rw [h192]; exact accepts192
  by_cases h193 : i = 193
  · rw [h193]; exact accepts193
  by_cases h194 : i = 194
  · rw [h194]; exact accepts194
  by_cases h195 : i = 195
  · rw [h195]; exact accepts195
  by_cases h196 : i = 196
  · rw [h196]; exact accepts196
  by_cases h197 : i = 197
  · rw [h197]; exact accepts197
  by_cases h198 : i = 198
  · rw [h198]; exact accepts198
  by_cases h199 : i = 199
  · rw [h199]; exact accepts199
  by_cases h200 : i = 200
  · rw [h200]; exact accepts200
  by_cases h201 : i = 201
  · rw [h201]; exact accepts201
  by_cases h202 : i = 202
  · rw [h202]; exact accepts202
  rw [show i = 203 by omega]; exact accepts203
end Erdos23Residual25D12
