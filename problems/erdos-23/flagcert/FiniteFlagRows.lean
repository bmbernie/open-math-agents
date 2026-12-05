import FiniteRootedCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-! Finite certificate rows conditioned on ordered roots. -/

namespace Erdos23Finite

open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Choose the color prescribed by the profile, or use the individual vertex's coin. -/
def sampledColor (fixed : V → Option Bool) (coins : V → Bool) (i : V) : Bool :=
  (fixed i).getD (coins i)

/-- An expected monochromatic edge weight, multiplied by two. -/
def doubledExpectedWeight (fixed : V → Option Bool) (w : V → V → ℤ) (i j : V) : ℤ :=
  match fixed i, fixed j with
  | .some x, .some y => if x = y then 2 * w i j else 0
  | _, _ => w i j

private def flipped (i : V) (c : V → Bool) (j : V) : Bool :=
  if j = i then !(c j) else c j

omit [Fintype V] in
private theorem flipped_flipped (i : V) (c : V → Bool) :
    flipped i (flipped i c) = c := by
  funext j
  by_cases hj : j = i <;> simp [flipped, hj]

private def flipCoin (i : V) : (V → Bool) ≃ (V → Bool) where
  toFun := flipped i
  invFun := flipped i
  left_inv := flipped_flipped i
  right_inv := flipped_flipped i

private theorem flipCoin_eq (i : V) (c : V → Bool) : (flipCoin i c) i = !(c i) := by
  simp [flipCoin, flipped]

private theorem flipCoin_ne (i j : V) (c : V → Bool) (h : j ≠ i) :
    (flipCoin i c) j = c j := by
  simp [flipCoin, flipped, h]

private theorem coin_sum_of_free (fixed : V → Option Bool) (z : ℤ) (i j : V)
    (hne : i ≠ j) (hi : fixed i = none) :
    2 * (∑ c : V → Bool, if sampledColor fixed c i = sampledColor fixed c j then z else 0) =
      (Fintype.card (V → Bool) : ℤ) * z := by
  classical
  let score (c : V → Bool) := if sampledColor fixed c i = sampledColor fixed c j then z else 0
  have hterm (c : V → Bool) : score c + score (flipCoin i c) = z := by
    unfold score
    simp only [sampledColor, hi, Option.getD_none, flipCoin_eq, flipCoin_ne i j c hne.symm]
    cases c i <;> cases (fixed j).getD (c j) <;> simp
  change 2 * (∑ c, score c) = _
  calc
    _ = (∑ c, score c) + ∑ c, score (flipCoin i c) := by
      rw [(flipCoin i).sum_comp, two_mul]
    _ = _ := by
      rw [← sum_add_distrib]
      simp [hterm]

private theorem sum_coin_edge (fixed : V → Option Bool) (w : V → V → ℤ)
    (hdiag : ∀ i, w i i = 0) (i j : V) :
    2 * (∑ c : V → Bool, if sampledColor fixed c i = sampledColor fixed c j then w i j else 0) =
      (Fintype.card (V → Bool) : ℤ) * doubledExpectedWeight fixed w i j := by
  classical
  by_cases hij : i = j
  · subst j
    simp [hdiag, doubledExpectedWeight]
    split <;> simp
  cases hi : fixed i with
  | none => simpa [doubledExpectedWeight, hi] using coin_sum_of_free fixed (w i j) i j hij hi
  | some a =>
    cases hj : fixed j with
    | none =>
      simpa [doubledExpectedWeight, hi, hj, eq_comm (a := sampledColor fixed _ j)] using
        coin_sum_of_free fixed (w i j) j i (Ne.symm hij) hj
    | some b =>
      by_cases hab : a = b <;> (simp [doubledExpectedWeight, sampledColor, hi, hj, hab]; ring)

/-- Average a cut lower bound over independent fair coins at all the unspecified vertices. -/
theorem doubledExpectedWeight_bound (fixed : V → Option Bool) (w : V → V → ℤ)
    (hdiag : ∀ i, w i i = 0) (threshold : ℤ)
    (hcut : ∀ c : V → Bool, threshold ≤
      ∑ i, ∑ j, if c i = c j then w i j else 0) :
    2 * threshold ≤ ∑ i, ∑ j, doubledExpectedWeight fixed w i j := by
  classical
  let M : ℤ := Fintype.card (V → Bool)
  have hM : 0 < M := Int.natCast_pos.2 (Fintype.card_pos (α := V → Bool))
  have low := sum_le_sum (s := (univ : Finset (V → Bool)))
    (fun (c : V → Bool) _ => hcut (sampledColor fixed c))
  simp only [sum_const, card_univ, nsmul_eq_mul] at low
  have eqavg : 2 * (∑ c : V → Bool, ∑ i, ∑ j,
      if sampledColor fixed c i = sampledColor fixed c j then w i j else 0) =
      M * ∑ i, ∑ j, doubledExpectedWeight fixed w i j := by
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (V → Bool)))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := (univ : Finset (V → Bool)))]
    apply sum_congr rfl
    intro j _
    simpa only [M, mul_sum] using sum_coin_edge fixed w hdiag i j
  have hh := mul_le_mul_of_nonneg_left low (by decide : (0 : ℤ) ≤ 2)
  rw [eqavg, show 2 * (M * threshold) = M * (2 * threshold) by ring] at hh
  exact (mul_le_mul_iff_right₀ hM).1 hh

/-- Sample an expected cut row over two ordered outer vertices. -/
theorem sum_sampleExpectedCut_nonneg {k : ℕ}
    (selectRoot : (Fin k ↪ V) → Prop) [DecidablePred selectRoot]
    (threshold : ℤ) (fixed : (Fin k ↪ V) → V → Option Bool) (w : V → V → ℤ)
    (symm : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (obstruction : ∀ c : V → Bool, threshold ≤ ∑ i, ∑ j, if c i = c j then w i j else 0) :
    0 ≤ ∑ e : Fin (k + 2) ↪ V, let root := (Fin.castAddEmb 2).trans e
      if selectRoot root then sampleCut ((Fintype.card V - k : ℕ) : ℤ) (2 * threshold)
        (doubledExpectedWeight (fixed root) w)
        root (e (Fin.natAdd k 0)) (e (Fin.natAdd k 1)) else 0 := by
  have hsymm (root : Fin k ↪ V) (i j : V) :
      doubledExpectedWeight (fixed root) w i j = doubledExpectedWeight (fixed root) w j i := by
    unfold doubledExpectedWeight
    cases fixed root i <;> cases fixed root j <;> simp [symm i j, eq_comm]
  have hdiag (root : Fin k ↪ V) (i : V) : doubledExpectedWeight (fixed root) w i i = 0 := by
    unfold doubledExpectedWeight
    cases fixed root i <;> simp [diag]
  exact sum_sampleCut_nonneg selectRoot (2 * threshold)
    (fun root => doubledExpectedWeight (fixed root) w) hsymm hdiag
    (fun root _ => doubledExpectedWeight_bound (fixed root) w diag threshold obstruction)

/-- One-point score for a root-local linear inequality. -/
def sampleLinear {k : ℕ} (R : ℤ) (constant : (Fin k ↪ V) → ℤ)
    (contribution : (Fin k ↪ V) → V → ℤ) (root : Fin k ↪ V) (outer : V) : ℤ :=
  constant root + (∑ i, contribution root (root i)) + R * contribution root outer

private def oneEmbeddingEquiv (X : Type*) : (Fin 1 ↪ X) ≃ X where
  toFun e := e 0
  invFun x := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    change e 0 = e i
    rw [hi]
  right_inv _ := rfl

/-- Average an inequality on a root vertex's adjacency profile or degree over an
ordered root and one independent outer position. -/
theorem sum_sampleLinear_nonneg {k : ℕ}
    (selectRoot : (Fin k ↪ V) → Prop) [DecidablePred selectRoot]
    (constant : (Fin k ↪ V) → ℤ) (contribution : (Fin k ↪ V) → V → ℤ)
    (obstruction : ∀ root, selectRoot root →
      0 ≤ constant root + ∑ v, contribution root v) :
    0 ≤ ∑ e : Fin (k + 1) ↪ V, let root := (Fin.castAddEmb 1).trans e
      if selectRoot root then sampleLinear ((Fintype.card V - k : ℕ) : ℤ)
        constant contribution root (e (Fin.natAdd k 0)) else 0 := by
  classical
  let R : ℤ := (Fintype.card V - k : ℕ)
  let score (pair : Σ root : Fin k ↪ V, Fin 1 ↪ ↥(Set.range root)ᶜ) :=
    if selectRoot pair.1 then sampleLinear R constant contribution pair.1 (pair.2 0) else 0
  have hsum : 0 ≤ ∑ pair, score pair := by
    rw [Fintype.sum_sigma]
    apply sum_nonneg
    intro root _
    by_cases hr : selectRoot root
    · simp only [score, if_pos hr]
      let A : Finset V := univ.map root
      have hR : ((Aᶜ : Finset V).card : ℤ) = R := by
        simp [A, R, card_compl]
      let align : (↥(Set.range root)ᶜ : Type _) ≃ ↥(Aᶜ) :=
        Equiv.subtypeEquivProp (by ext v; simp [A])
      let ree := (oneEmbeddingEquiv ↥(Set.range root)ᶜ).trans align
      have heq :
          (∑ dst : Fin 1 ↪ ↥(Set.range root)ᶜ,
            sampleLinear R constant contribution root (dst 0)) =
              ∑ a ∈ Aᶜ, sampleLinear R constant contribution root a := by
        exact (ree.sum_comp (fun a => sampleLinear R constant contribution root a)).trans
          (sum_coe_sort _ _)
      rw [heq]
      have splitSum :
          (∑ i, contribution root (root i)) + ∑ a ∈ Aᶜ, contribution root a =
            ∑ a, contribution root a := by
        simpa only [A, sum_map, union_compl] using
          (sum_union (f := contribution root) (disjoint_compl_right : Disjoint A Aᶜ)).symm
      have hid :
          (∑ a ∈ Aᶜ, sampleLinear R constant contribution root a) =
            R * (constant root + ∑ a, contribution root a) := by
        simp only [sampleLinear, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hR]
        rw [← splitSum]
        ring
      rw [hid]
      exact mul_nonneg (Int.natCast_nonneg _) (obstruction root hr)
    · simp [score, hr]
  rw [← (splitSample k 1 V).sum_comp score] at hsum
  exact hsum

end Erdos23Finite
