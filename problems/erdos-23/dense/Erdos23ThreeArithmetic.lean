import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Arithmetic for the neighborhood profiles of a vertex of degree three. -/

namespace Erdos23ThreeArithmetic

private abbrev sizeOK (z B b₀ b₁ a₀ a₁ : ℕ) : Prop :=
  b₀ + b₁ ≤ B ∧ a₀ + a₁ + B + z ≤ 22 ∧
    let b₂ := B - (b₀ + b₁)
    let a₂ := 22 - (a₀ + a₁ + B + z)
    let l₀ := 26 - (z + B - b₀)
    let l₁ := 26 - (z + B - b₁)
    let l₂ := 26 - (z + B - b₂)
    a₀ + z + B - b₀ ≤ 11 ∧ a₁ + z + B - b₁ ≤ 11 ∧ a₂ + z + B - b₂ ≤ 11 ∧
    l₀ ≤ a₁ * a₂ ∧ l₁ ≤ a₀ * a₂ ∧ l₂ ≤ a₀ * a₁ ∧
    l₀ + l₁ + l₂ + a₀ + a₁ + a₂ + 2 * B + 3 * z + a₀ * b₀ + a₁ * b₁ + a₂ * b₂ ≤ 100 ∧
    a₀ * l₀ + a₁ * l₁ + a₂ * l₂ ≤ 2 * a₀ * a₁ * a₂

private def checkSizes (z B : ℕ) : Bool :=
  (List.range (B + 1)).all fun b₀ =>
    (List.range (B + 1 - b₀)).all fun b₁ =>
      (List.range (12 - z - B + b₀)).all fun a₀ =>
        (List.range (12 - z - B + b₁)).all fun a₁ =>
          decide (¬ sizeOK z B b₀ b₁ a₀ a₁)

private theorem checkSizes_true (z B : ℕ) (hz : 1 ≤ z) (hB : 1 ≤ B)
    (hzb : 2 * z + B ≤ 11) : checkSizes z B = true := by
  have hz' : z ≤ 5 := by omega
  have hB' : B ≤ 11 - 2 * z := by omega
  interval_cases z <;> norm_num at hB' <;> interval_cases B <;> decide +kernel

theorem no_double_profiles
    (a₀ a₁ a₂ b₀ b₁ b₂ z e₀ e₁ e₂ : ℕ)
    (hz : 1 ≤ z)
    (hcount : a₀ + a₁ + a₂ + b₀ + b₁ + b₂ + z = 22)
    (hr₀ : a₀ + z + b₁ + b₂ ≤ 11)
    (hr₁ : a₁ + z + b₀ + b₂ ≤ 11)
    (hr₂ : a₂ + z + b₀ + b₁ ≤ 11)
    (hm : e₀ + e₁ + e₂ + a₀ + a₁ + a₂ + 2 * (b₀ + b₁ + b₂) + 3 * z +
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ ≤ 100)
    (he₀ : e₀ ≤ a₁ * a₂) (he₁ : e₁ ≤ a₀ * a₂) (he₂ : e₂ ≤ a₀ * a₁)
    (hc₀ : 26 ≤ e₀ + z + b₁ + b₂) (hc₁ : 26 ≤ e₁ + z + b₀ + b₂)
    (hc₂ : 26 ≤ e₂ + z + b₀ + b₁)
    (ht : a₀ * e₀ + a₁ * e₁ + a₂ * e₂ ≤ 2 * a₀ * a₁ * a₂) :
    b₀ + b₁ + b₂ = 0 := by
  by_contra! hb
  let B := b₀ + b₁ + b₂
  have hB : 1 ≤ B := by omega
  have hzb : 2 * z + B ≤ 11 := by omega
  have h2 : b₀ ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
  have h3 : b₁ ∈ List.range (B + 1 - b₀) := List.mem_range.mpr (by omega)
  have h4 : a₀ ∈ List.range (12 - z - B + b₀) := List.mem_range.mpr (by omega)
  have h5 : a₁ ∈ List.range (12 - z - B + b₁) := List.mem_range.mpr (by omega)
  have hn := checkSizes_true z B hz hB hzb
  unfold checkSizes at hn
  simp only [List.all_eq_true, decide_eq_true_eq] at hn
  apply hn b₀ h2 b₁ h3 a₀ h4 a₁ h5
  simp only [sizeOK, show B - (b₀ + b₁) = b₂ by omega,
    show 22 - (a₀ + a₁ + B + z) = a₂ by omega]
  let l₀ := 26 - (z + B - b₀)
  let l₁ := 26 - (z + B - b₁)
  let l₂ := 26 - (z + B - b₂)
  have hl₀ : l₀ ≤ e₀ := by omega
  have hl₁ : l₁ ≤ e₁ := by omega
  have hl₂ : l₂ ≤ e₂ := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    hl₀.trans he₀, hl₁.trans he₁, hl₂.trans he₂, by omega, ?_⟩
  calc
    a₀ * l₀ + a₁ * l₁ + a₂ * l₂ ≤ a₀ * e₀ + a₁ * e₁ + a₂ * e₂ :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hl₀) (Nat.mul_le_mul_left _ hl₁))
        (Nat.mul_le_mul_left _ hl₂)
    _ ≤ 2 * a₀ * a₁ * a₂ := ht

private theorem tangent_check :
    ∀ p q : Fin 12, p.val ≤ q.val + 6 → q.val ≤ p.val + 6 →
      4 * (p.val + q.val) ≤
        p.val * q.val + 16 + 2 * (p.val - (q.val + 1) + (q.val - (p.val + 1))) := by
  decide +kernel

theorem product_tangent (p q : ℕ) (hp : p ≤ 11) (hq : q ≤ 11)
    (hpq : p ≤ q + 6) (hqp : q ≤ p + 6) :
    4 * (p + q) ≤ p * q + 16 + 2 * (p - (q + 1) + (q - (p + 1))) :=
  tangent_check ⟨p,by omega⟩ ⟨q,by omega⟩ hpq hqp

private theorem size_ge_seven (a e z : ℕ) (he : e ≤ 26) (hz : 1 ≤ z)
    (h : 12 + 2 * z + 2 * e + 16 * a ≤ a * e) :
    7 ≤ a := by
  by_contra! ha
  interval_cases a <;> norm_num at h <;> omega

theorem no_single_profiles (a₀ a₁ a₂ z e₀ e₁ e₂ : ℕ)
    (hz : 1 ≤ z)
    (hA : a₀ + a₁ + a₂ + z = 22)
    (hE : e₀ + e₁ + e₂ + 2 * z ≤ 78)
    (hc₀ : 26 ≤ e₀ + z) (hc₁ : 26 ≤ e₁ + z) (hc₂ : 26 ≤ e₂ + z)
    (ht₀ : 12 + 2 * z + 2 * e₀ + 16 * a₀ ≤ a₀ * e₀)
    (ht₁ : 12 + 2 * z + 2 * e₁ + 16 * a₁ ≤ a₁ * e₁)
    (ht₂ : 12 + 2 * z + 2 * e₂ + 16 * a₂ ≤ a₂ * e₂) :
    False := by
  have ha₀ := size_ge_seven a₀ e₀ z (by omega) hz ht₀
  have ha₁ := size_ge_seven a₁ e₁ z (by omega) hz ht₁
  have ha₂ := size_ge_seven a₂ e₂ z (by omega) hz ht₂
  have hz1 : z = 1 := by omega
  have ha₀' : a₀ = 7 := by omega
  have ha₁' : a₁ = 7 := by omega
  have ha₂' : a₂ = 7 := by omega
  rw [hz1,ha₀'] at ht₀
  rw [hz1,ha₁'] at ht₁
  rw [hz1,ha₂'] at ht₂
  omega

end Erdos23ThreeArithmetic

