import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets168 : Array ℕ := #[]
private def witnesses168 : ℕ × ℕ := (0, 0x0)
private theorem source168 : table11.word 168 = 0x4610619c48a5b3 := by decide +kernel
private theorem verified168 : checkLocalExtensions 11 26 0x4610619c48a5b3 targets168 witnesses168 = true := by
  decide +kernel
private theorem indices168 : checkTargetIndices table12 targets168 [] = true := by
  decide +kernel
private theorem accepts168 : LocalRowAccepted (table11.word 168) :=
  acceptLocalRow source168 verified168 indices168

private def targets169 : Array ℕ := #[0x3412c01919e0499b3, 0x3182848619e0499b3, 0x33020c9819c48a5b3]
private def witnesses169 : ℕ × ℕ := (4, 0x6a497b518302000005840000a9b87654321000020498000035879a21b40600010491000046879a21b30500010489)
private theorem source169 : table11.word 169 = 0x4c10619c48a5b3 := by decide +kernel
private theorem verified169 : checkLocalExtensions 11 26 0x4c10619c48a5b3 targets169 witnesses169 = true := by
  decide +kernel
private theorem indices169 : checkTargetIndices table12 targets169 [6, 23, 143] = true := by
  decide +kernel
private theorem accepts169 : LocalRowAccepted (table11.word 169) :=
  acceptLocalRow source169 verified169 indices169

private def targets170 : Array ℕ := #[0x340a0c6219c48a5b3, 0x340a0c6419c48a5b3]
private def witnesses170 : ℕ × ℕ := (3, 0xa9b276543810000105600000a9b876543210000104640000a9b87654321000000462)
private theorem source170 : table11.word 170 = 0x5030619c48a5b3 := by decide +kernel
private theorem verified170 : checkLocalExtensions 11 26 0x5030619c48a5b3 targets170 witnesses170 = true := by
  decide +kernel
private theorem indices170 : checkTargetIndices table12 targets170 [133, 140] = true := by
  decide +kernel
private theorem accepts170 : LocalRowAccepted (table11.word 170) :=
  acceptLocalRow source170 verified170 indices170

private def targets171 : Array ℕ := #[0x34420c6219c48a5b3, 0x34420c6419c48a5b3]
private def witnesses171 : ℕ × ℕ := (3, 0xa9b276543810000105600000a9b876543210000104640000a9b87654321000000462)
private theorem source171 : table11.word 171 = 0x5110619c48a5b3 := by decide +kernel
private theorem verified171 : checkLocalExtensions 11 26 0x5110619c48a5b3 targets171 witnesses171 = true := by
  decide +kernel
private theorem indices171 : checkTargetIndices table12 targets171 [135, 141] = true := by
  decide +kernel
private theorem accepts171 : LocalRowAccepted (table11.word 171) :=
  acceptLocalRow source171 verified171 indices171

private def targets172 : Array ℕ := #[]
private def witnesses172 : ℕ × ℕ := (0, 0x0)
private theorem source172 : table11.word 172 = 0x2492419c48a5b3 := by decide +kernel
private theorem verified172 : checkLocalExtensions 11 26 0x2492419c48a5b3 targets172 witnesses172 = true := by
  decide +kernel
private theorem indices172 : checkTargetIndices table12 targets172 [] = true := by
  decide +kernel
private theorem accepts172 : LocalRowAccepted (table11.word 172) :=
  acceptLocalRow source172 verified172 indices172

private def targets173 : Array ℕ := #[0x340a892419c48a5b3, 0x3442892419c48a5b3]
private def witnesses173 : ℕ × ℕ := (3, 0xb9a875634210000106900000ba9876543210000106880000ba987654321000000681)
private theorem source173 : table11.word 173 = 0x2892419c48a5b3 := by decide +kernel
private theorem verified173 : checkLocalExtensions 11 26 0x2892419c48a5b3 targets173 witnesses173 = true := by
  decide +kernel
private theorem indices173 : checkTargetIndices table12 targets173 [144, 146] = true := by
  decide +kernel
private theorem accepts173 : LocalRowAccepted (table11.word 173) :=
  acceptLocalRow source173 verified173 indices173

private def targets174 : Array ℕ := #[]
private def witnesses174 : ℕ × ℕ := (0, 0x0)
private theorem source174 : table11.word 174 = 0x4132419c48a5b3 := by decide +kernel
private theorem verified174 : checkLocalExtensions 11 26 0x4132419c48a5b3 targets174 witnesses174 = true := by
  decide +kernel
private theorem indices174 : checkTargetIndices table12 targets174 [] = true := by
  decide +kernel
private theorem accepts174 : LocalRowAccepted (table11.word 174) :=
  acceptLocalRow source174 verified174 indices174

private def targets175 : Array ℕ := #[]
private def witnesses175 : ℕ × ℕ := (0, 0x0)
private theorem source175 : table11.word 175 = 0x4232419c48a5b3 := by decide +kernel
private theorem verified175 : checkLocalExtensions 11 26 0x4232419c48a5b3 targets175 witnesses175 = true := by
  decide +kernel
private theorem indices175 : checkTargetIndices table12 targets175 [] = true := by
  decide +kernel
private theorem accepts175 : LocalRowAccepted (table11.word 175) :=
  acceptLocalRow source175 verified175 indices175

private def targets176 : Array ℕ := #[]
private def witnesses176 : ℕ × ℕ := (0, 0x0)
private theorem source176 : table11.word 176 = 0x4312419c48a5b3 := by decide +kernel
private theorem verified176 : checkLocalExtensions 11 26 0x4312419c48a5b3 targets176 witnesses176 = true := by
  decide +kernel
private theorem indices176 : checkTargetIndices table12 targets176 [] = true := by
  decide +kernel
private theorem accepts176 : LocalRowAccepted (table11.word 176) :=
  acceptLocalRow source176 verified176 indices176

private def targets177 : Array ℕ := #[0x3442842619c48a5b3, 0x34420c6219c48a5b3, 0x340a892419c48a5b3]
private def witnesses177 : ℕ × ℕ := (6, 0x462b173a8905000005600000ab98765432100002054400009a2b57368401000005420000468b173a29050000046400009a8b243657010001046200009a8b5736240100000446)
private theorem source177 : table11.word 177 = 0x5032419c48a5b3 := by decide +kernel
private theorem verified177 : checkLocalExtensions 11 26 0x5032419c48a5b3 targets177 witnesses177 = true := by
  decide +kernel
private theorem indices177 : checkTargetIndices table12 targets177 [134, 135, 144] = true := by
  decide +kernel
private theorem accepts177 : LocalRowAccepted (table11.word 177) :=
  acceptLocalRow source177 verified177 indices177

private def targets178 : Array ℕ := #[0x3482882619c48a5b3, 0x3442486219c48a5b3, 0x3442892419c48a5b3]
private def witnesses178 : ℕ × ℕ := (6, 0x7a196b452308000005600000ab9876543210000205440000a9b2756348100000054200007a196b458302000004640000a9b876543210000104620000a9b87563421000000446)
private theorem source178 : table11.word 178 = 0x5112419c48a5b3 := by decide +kernel
private theorem verified178 : checkLocalExtensions 11 26 0x5112419c48a5b3 targets178 witnesses178 = true := by
  decide +kernel
private theorem indices178 : checkTargetIndices table12 targets178 [136, 139, 146] = true := by
  decide +kernel
private theorem accepts178 : LocalRowAccepted (table11.word 178) :=
  acceptLocalRow source178 verified178 indices178

private def targets179 : Array ℕ := #[0x3442882619c48a5b3, 0x3482c02619c48a5b3, 0x3482486219c48a5b3, 0x3442892419c48a5b3]
private def witnesses179 : ℕ × ℕ := (6, 0xa791b6543280000105600000a9b875634210000305440000a9b275634810000005420000a791b6543820000104640000a9b876543210000204620000a9b87563421000000446)
private theorem source179 : table11.word 179 = 0x5212419c48a5b3 := by decide +kernel
private theorem verified179 : checkLocalExtensions 11 26 0x5212419c48a5b3 targets179 witnesses179 = true := by
  decide +kernel
private theorem indices179 : checkTargetIndices table12 targets179 [17, 137, 138, 146] = true := by
  decide +kernel
private theorem accepts179 : LocalRowAccepted (table11.word 179) :=
  acceptLocalRow source179 verified179 indices179

theorem localBlock14 (i : ℕ) (hi : 168 ≤ i ∧ i < 180) :
    LocalRowAccepted (table11.word i) := by
  by_cases h168 : i = 168
  · rw [h168]; exact accepts168
  by_cases h169 : i = 169
  · rw [h169]; exact accepts169
  by_cases h170 : i = 170
  · rw [h170]; exact accepts170
  by_cases h171 : i = 171
  · rw [h171]; exact accepts171
  by_cases h172 : i = 172
  · rw [h172]; exact accepts172
  by_cases h173 : i = 173
  · rw [h173]; exact accepts173
  by_cases h174 : i = 174
  · rw [h174]; exact accepts174
  by_cases h175 : i = 175
  · rw [h175]; exact accepts175
  by_cases h176 : i = 176
  · rw [h176]; exact accepts176
  by_cases h177 : i = 177
  · rw [h177]; exact accepts177
  by_cases h178 : i = 178
  · rw [h178]; exact accepts178
  rw [show i = 179 by omega]; exact accepts179
end Erdos23Residual25D12
