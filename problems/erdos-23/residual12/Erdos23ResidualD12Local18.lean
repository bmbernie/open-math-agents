import Erdos23ResidualD12Local

namespace Erdos23Residual25D12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private def targets204 : Array ℕ := #[]
private def witnesses204 : ℕ × ℕ := (0, 0x0)
private theorem source204 : table11.word 204 = 0x44449c10c365b3 := by decide +kernel
private theorem verified204 : checkLocalExtensions 11 26 0x44449c10c365b3 targets204 witnesses204 = true := by
  decide +kernel
private theorem indices204 : checkTargetIndices table12 targets204 [] = true := by
  decide +kernel
private theorem accepts204 : LocalRowAccepted (table11.word 204) :=
  acceptLocalRow source204 verified204 indices204

private def targets205 : Array ℕ := #[0x39013058c10c365b3]
private def witnesses205 : ℕ × ℕ := (1, 0xba987654321000000720)
private theorem source205 : table11.word 205 = 0x13058c10c365b3 := by decide +kernel
private theorem verified205 : checkLocalExtensions 11 26 0x13058c10c365b3 targets205 witnesses205 = true := by
  decide +kernel
private theorem indices205 : checkTargetIndices table12 targets205 [8] = true := by
  decide +kernel
private theorem accepts205 : LocalRowAccepted (table11.word 205) :=
  acceptLocalRow source205 verified205 indices205

private def targets206 : Array ℕ := #[]
private def witnesses206 : ℕ × ℕ := (0, 0x0)
private theorem source206 : table11.word 206 = 0x44458c10c365b3 := by decide +kernel
private theorem verified206 : checkLocalExtensions 11 26 0x44458c10c365b3 targets206 witnesses206 = true := by
  decide +kernel
private theorem indices206 : checkTargetIndices table12 targets206 [] = true := by
  decide +kernel
private theorem accepts206 : LocalRowAccepted (table11.word 206) :=
  acceptLocalRow source206 verified206 indices206

private def targets207 : Array ℕ := #[0x39013058c10c365b3, 0x3442892419c48a5b3, 0x39019019c10c365b3]
private def witnesses207 : ℕ × ℕ := (6, 0x8072a5b36194000104d000008072a5b46193000104c80000a9b543876210000204c10000ab98765432100000049800009632a85741b00001049100009642a85731b000010489)
private theorem source207 : table11.word 207 = 0x64058c10c365b3 := by decide +kernel
private theorem verified207 : checkLocalExtensions 11 26 0x64058c10c365b3 targets207 witnesses207 = true := by
  decide +kernel
private theorem indices207 : checkTargetIndices table12 targets207 [8, 146, 150] = true := by
  decide +kernel
private theorem accepts207 : LocalRowAccepted (table11.word 207) :=
  acceptLocalRow source207 verified207 indices207

private def targets208 : Array ℕ := #[]
private def witnesses208 : ℕ × ℕ := (0, 0x0)
private theorem source208 : table11.word 208 = 0x33090692365b3 := by decide +kernel
private theorem verified208 : checkLocalExtensions 11 26 0x33090692365b3 targets208 witnesses208 = true := by
  decide +kernel
private theorem indices208 : checkTargetIndices table12 targets208 [] = true := by
  decide +kernel
private theorem accepts208 : LocalRowAccepted (table11.word 208) :=
  acceptLocalRow source208 verified208 indices208

private def targets209 : Array ℕ := #[]
private def witnesses209 : ℕ × ℕ := (0, 0x0)
private theorem source209 : table11.word 209 = 0x33221192365b3 := by decide +kernel
private theorem verified209 : checkLocalExtensions 11 26 0x33221192365b3 targets209 witnesses209 = true := by
  decide +kernel
private theorem indices209 : checkTargetIndices table12 targets209 [] = true := by
  decide +kernel
private theorem accepts209 : LocalRowAccepted (table11.word 209) :=
  acceptLocalRow source209 verified209 indices209

private def targets210 : Array ℕ := #[]
private def witnesses210 : ℕ × ℕ := (0, 0x0)
private theorem source210 : table11.word 210 = 0x93221192365b3 := by decide +kernel
private theorem verified210 : checkLocalExtensions 11 26 0x93221192365b3 targets210 witnesses210 = true := by
  decide +kernel
private theorem indices210 : checkTargetIndices table12 targets210 [] = true := by
  decide +kernel
private theorem accepts210 : LocalRowAccepted (table11.word 210) :=
  acceptLocalRow source210 verified210 indices210

private def targets211 : Array ℕ := #[]
private def witnesses211 : ℕ × ℕ := (0, 0x0)
private theorem source211 : table11.word 211 = 0xb1221192365b3 := by decide +kernel
private theorem verified211 : checkLocalExtensions 11 26 0xb1221192365b3 targets211 witnesses211 = true := by
  decide +kernel
private theorem indices211 : checkTargetIndices table12 targets211 [] = true := by
  decide +kernel
private theorem accepts211 : LocalRowAccepted (table11.word 211) :=
  acceptLocalRow source211 verified211 indices211

private def targets212 : Array ℕ := #[]
private def witnesses212 : ℕ × ℕ := (0, 0x0)
private theorem source212 : table11.word 212 = 0x640061992365b3 := by decide +kernel
private theorem verified212 : checkLocalExtensions 11 26 0x640061992365b3 targets212 witnesses212 = true := by
  decide +kernel
private theorem indices212 : checkTargetIndices table12 targets212 [] = true := by
  decide +kernel
private theorem accepts212 : LocalRowAccepted (table11.word 212) :=
  acceptLocalRow source212 verified212 indices212

private def targets213 : Array ℕ := #[]
private def witnesses213 : ℕ × ℕ := (0, 0x0)
private theorem source213 : table11.word 213 = 0x640091992365b3 := by decide +kernel
private theorem verified213 : checkLocalExtensions 11 26 0x640091992365b3 targets213 witnesses213 = true := by
  decide +kernel
private theorem indices213 : checkTargetIndices table12 targets213 [] = true := by
  decide +kernel
private theorem accepts213 : LocalRowAccepted (table11.word 213) :=
  acceptLocalRow source213 verified213 indices213

private def targets214 : Array ℕ := #[]
private def witnesses214 : ℕ × ℕ := (0, 0x0)
private theorem source214 : table11.word 214 = 0x640111992365b3 := by decide +kernel
private theorem verified214 : checkLocalExtensions 11 26 0x640111992365b3 targets214 witnesses214 = true := by
  decide +kernel
private theorem indices214 : checkTargetIndices table12 targets214 [] = true := by
  decide +kernel
private theorem accepts214 : LocalRowAccepted (table11.word 214) :=
  acceptLocalRow source214 verified214 indices214

private def targets215 : Array ℕ := #[]
private def witnesses215 : ℕ × ℕ := (0, 0x0)
private theorem source215 : table11.word 215 = 0xc191992365b3 := by decide +kernel
private theorem verified215 : checkLocalExtensions 11 26 0xc191992365b3 targets215 witnesses215 = true := by
  decide +kernel
private theorem indices215 : checkTargetIndices table12 targets215 [] = true := by
  decide +kernel
private theorem accepts215 : LocalRowAccepted (table11.word 215) :=
  acceptLocalRow source215 verified215 indices215

theorem localBlock17 (i : ℕ) (hi : 204 ≤ i ∧ i < 216) :
    LocalRowAccepted (table11.word i) := by
  by_cases h204 : i = 204
  · rw [h204]; exact accepts204
  by_cases h205 : i = 205
  · rw [h205]; exact accepts205
  by_cases h206 : i = 206
  · rw [h206]; exact accepts206
  by_cases h207 : i = 207
  · rw [h207]; exact accepts207
  by_cases h208 : i = 208
  · rw [h208]; exact accepts208
  by_cases h209 : i = 209
  · rw [h209]; exact accepts209
  by_cases h210 : i = 210
  · rw [h210]; exact accepts210
  by_cases h211 : i = 211
  · rw [h211]; exact accepts211
  by_cases h212 : i = 212
  · rw [h212]; exact accepts212
  by_cases h213 : i = 213
  · rw [h213]; exact accepts213
  by_cases h214 : i = 214
  · rw [h214]; exact accepts214
  rw [show i = 215 by omega]; exact accepts215
end Erdos23Residual25D12
