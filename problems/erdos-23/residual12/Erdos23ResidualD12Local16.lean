import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets180 : Array ℕ := #[0x3482c02619c48a5b3, 0x34420c6419c48a5b3, 0x3302309864c48a5b3]
private def witnesses180 : ℕ × ℕ := (6, 0xba987654321000020660000075981036ab4200000644000085a720369b4100000642000076981045ab3200000624000086a720459b310000062200008a6b5709243100010606)
private theorem source180 : table11.word 180 = 0x2309864c48a5b3 := by decide +kernel
private theorem verified180 : checkLocalExtensions 11 26 0x2309864c48a5b3 targets180 witnesses180 = true := by
  decide +kernel
private theorem indices180 : checkTargetIndices table12 targets180 [137, 141, 147] = true := by
  decide +kernel
private theorem accepts180 : LocalRowAccepted (table11.word 180) :=
  acceptLocalRow source180 verified180 indices180

private def targets181 : Array ℕ := #[0x34f026816d0a4873, 0x310b094219e0499b3, 0x33020c9819c48a5b3]
private def witnesses181 : ℕ × ℕ := (5, 0x1ab8974635200000049800009a7b1436580200020464000024869a37b15000010462000057869a34b12000010446000067859a43b12000010426)
private theorem source181 : table11.word 181 = 0x6029864c48a5b3 := by decide +kernel
private theorem verified181 : checkLocalExtensions 11 26 0x6029864c48a5b3 targets181 witnesses181 = true := by
  decide +kernel
private theorem indices181 : checkTargetIndices table12 targets181 [1, 64, 143] = true := by
  decide +kernel
private theorem accepts181 : LocalRowAccepted (table11.word 181) :=
  acceptLocalRow source181 verified181 indices181

private def targets182 : Array ℕ := #[]
private def witnesses182 : ℕ × ℕ := (0, 0x0)
private theorem source182 : table11.word 182 = 0x3219c10c365b3 := by decide +kernel
private theorem verified182 : checkLocalExtensions 11 26 0x3219c10c365b3 targets182 witnesses182 = true := by
  decide +kernel
private theorem indices182 : checkTargetIndices table12 targets182 [] = true := by
  decide +kernel
private theorem accepts182 : LocalRowAccepted (table11.word 182) :=
  acceptLocalRow source182 verified182 indices182

private def targets183 : Array ℕ := #[]
private def witnesses183 : ℕ × ℕ := (0, 0x0)
private theorem source183 : table11.word 183 = 0x4c19c10c365b3 := by decide +kernel
private theorem verified183 : checkLocalExtensions 11 26 0x4c19c10c365b3 targets183 witnesses183 = true := by
  decide +kernel
private theorem indices183 : checkTargetIndices table12 targets183 [] = true := by
  decide +kernel
private theorem accepts183 : LocalRowAccepted (table11.word 183) :=
  acceptLocalRow source183 verified183 indices183

private def targets184 : Array ℕ := #[]
private def witnesses184 : ℕ × ℕ := (0, 0x0)
private theorem source184 : table11.word 184 = 0x9219c10c365b3 := by decide +kernel
private theorem verified184 : checkLocalExtensions 11 26 0x9219c10c365b3 targets184 witnesses184 = true := by
  decide +kernel
private theorem indices184 : checkTargetIndices table12 targets184 [] = true := by
  decide +kernel
private theorem accepts184 : LocalRowAccepted (table11.word 184) :=
  acceptLocalRow source184 verified184 indices184

private def targets185 : Array ℕ := #[]
private def witnesses185 : ℕ × ℕ := (0, 0x0)
private theorem source185 : table11.word 185 = 0xb019c10c365b3 := by decide +kernel
private theorem verified185 : checkLocalExtensions 11 26 0xb019c10c365b3 targets185 witnesses185 = true := by
  decide +kernel
private theorem indices185 : checkTargetIndices table12 targets185 [] = true := by
  decide +kernel
private theorem accepts185 : LocalRowAccepted (table11.word 185) :=
  acceptLocalRow source185 verified185 indices185

private def targets186 : Array ℕ := #[0x39018219c10c365b3]
private def witnesses186 : ℕ × ℕ := (1, 0xba987654321000000720)
private theorem source186 : table11.word 186 = 0x18219c10c365b3 := by decide +kernel
private theorem verified186 : checkLocalExtensions 11 26 0x18219c10c365b3 targets186 witnesses186 = true := by
  decide +kernel
private theorem indices186 : checkTargetIndices table12 targets186 [145] = true := by
  decide +kernel
private theorem accepts186 : LocalRowAccepted (table11.word 186) :=
  acceptLocalRow source186 verified186 indices186

private def targets187 : Array ℕ := #[0x340a892419c48a5b3]
private def witnesses187 : ℕ × ℕ := (1, 0x8762ba94315000000720)
private theorem source187 : table11.word 187 = 0x12249c10c365b3 := by decide +kernel
private theorem verified187 : checkLocalExtensions 11 26 0x12249c10c365b3 targets187 witnesses187 = true := by
  decide +kernel
private theorem indices187 : checkTargetIndices table12 targets187 [144] = true := by
  decide +kernel
private theorem accepts187 : LocalRowAccepted (table11.word 187) :=
  acceptLocalRow source187 verified187 indices187

private def targets188 : Array ℕ := #[0x39019019c10c365b3]
private def witnesses188 : ℕ × ℕ := (1, 0xba987654321000000720)
private theorem source188 : table11.word 188 = 0x19019c10c365b3 := by decide +kernel
private theorem verified188 : checkLocalExtensions 11 26 0x19019c10c365b3 targets188 witnesses188 = true := by
  decide +kernel
private theorem indices188 : checkTargetIndices table12 targets188 [150] = true := by
  decide +kernel
private theorem accepts188 : LocalRowAccepted (table11.word 188) :=
  acceptLocalRow source188 verified188 indices188

private def targets189 : Array ℕ := #[]
private def witnesses189 : ℕ × ℕ := (0, 0x0)
private theorem source189 : table11.word 189 = 0x20c19c10c365b3 := by decide +kernel
private theorem verified189 : checkLocalExtensions 11 26 0x20c19c10c365b3 targets189 witnesses189 = true := by
  decide +kernel
private theorem indices189 : checkTargetIndices table12 targets189 [] = true := by
  decide +kernel
private theorem accepts189 : LocalRowAccepted (table11.word 189) :=
  acceptLocalRow source189 verified189 indices189

private def targets190 : Array ℕ := #[]
private def witnesses190 : ℕ × ℕ := (0, 0x0)
private theorem source190 : table11.word 190 = 0x44419c10c365b3 := by decide +kernel
private theorem verified190 : checkLocalExtensions 11 26 0x44419c10c365b3 targets190 witnesses190 = true := by
  decide +kernel
private theorem indices190 : checkTargetIndices table12 targets190 [] = true := by
  decide +kernel
private theorem accepts190 : LocalRowAccepted (table11.word 190) :=
  acceptLocalRow source190 verified190 indices190

private def targets191 : Array ℕ := #[]
private def witnesses191 : ℕ × ℕ := (0, 0x0)
private theorem source191 : table11.word 191 = 0x4c019c10c365b3 := by decide +kernel
private theorem verified191 : checkLocalExtensions 11 26 0x4c019c10c365b3 targets191 witnesses191 = true := by
  decide +kernel
private theorem indices191 : checkTargetIndices table12 targets191 [] = true := by
  decide +kernel
private theorem accepts191 : LocalRowAccepted (table11.word 191) :=
  acceptLocalRow source191 verified191 indices191

theorem localBlock15 (i : ℕ) (hi : 180 ≤ i ∧ i < 192) :
    LocalRowAccepted (table11.word i) := by
  by_cases h180 : i = 180
  · rw [h180]; exact accepts180
  by_cases h181 : i = 181
  · rw [h181]; exact accepts181
  by_cases h182 : i = 182
  · rw [h182]; exact accepts182
  by_cases h183 : i = 183
  · rw [h183]; exact accepts183
  by_cases h184 : i = 184
  · rw [h184]; exact accepts184
  by_cases h185 : i = 185
  · rw [h185]; exact accepts185
  by_cases h186 : i = 186
  · rw [h186]; exact accepts186
  by_cases h187 : i = 187
  · rw [h187]; exact accepts187
  by_cases h188 : i = 188
  · rw [h188]; exact accepts188
  by_cases h189 : i = 189
  · rw [h189]; exact accepts189
  by_cases h190 : i = 190
  · rw [h190]; exact accepts190
  rw [show i = 191 by omega]; exact accepts191
end Erdos23Residual25D12
