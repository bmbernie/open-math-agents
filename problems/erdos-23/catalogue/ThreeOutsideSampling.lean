import FiniteFlagMoments
import FiniteRootedCuts

/-! Exact lifting of constant, one-, two-, and three-vertex contributions. -/

namespace Erdos23Catalogue.ThreeOutsideSampling

open Finset Erdos23Finite
open scoped Classical

def padOne : Fin 1 ↪ Fin 3 := Fin.castLEEmb (by decide)

def padTwo : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

def raw {W : Type*} (n : ℕ) (C : ℤ) (L : (Fin 1 ↪ W) → ℤ) (P : (Fin 2 ↪ W) → ℤ)
    (T : (Fin 3 ↪ W) → ℤ) (e : Fin 3 ↪ W) : ℤ :=
  C + (n.descFactorial 1 : ℤ) * L (padOne.trans e) +
    (n.descFactorial 2 : ℤ) * P (padTwo.trans e) + (n.descFactorial 3 : ℤ) * T e

theorem sum_raw {W : Type*} [Fintype W] (C : ℤ) (L : (Fin 1 ↪ W) → ℤ)
    (P : (Fin 2 ↪ W) → ℤ) (T : (Fin 3 ↪ W) → ℤ) :
    (∑ e, raw (Fintype.card W) C L P T e) =
      ((Fintype.card W).descFactorial 3 : ℤ) * ((C + ∑ e, L e) + (∑ e, P e) + (∑ e, T e)) := by
  classical
  simp only [raw, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin, sum_restrictEmbedding]
  have degree (r : ℕ) (h : r ≤ 3) :
      ((Fintype.card W).descFactorial r : ℤ) * ((Fintype.card W - r).descFactorial (3 - r) : ℤ) =
        ((Fintype.card W).descFactorial 3 : ℤ) := by
    rw [mul_comm]
    exact_mod_cast Nat.descFactorial_mul_descFactorial (n := Fintype.card W) h
  rw [← mul_assoc, degree 1 (by decide), ← mul_assoc, degree 2 (by decide)]
  ring

/-- Every ambient nonnegative row with at most three outside vertices lifts to a
nonnegative sum over extensions of its root. -/
theorem sum_split_nonnegative {V : Type*} [Fintype V] (k : ℕ)
    (C : (Fin k ↪ V) → ℤ)
    (L : ∀ root : Fin k ↪ V, (Fin 1 ↪ ↥(Set.range root)ᶜ) → ℤ)
    (P : ∀ root : Fin k ↪ V, (Fin 2 ↪ ↥(Set.range root)ᶜ) → ℤ)
    (T : ∀ root : Fin k ↪ V, (Fin 3 ↪ ↥(Set.range root)ᶜ) → ℤ)
    (positive : ∀ root : Fin k ↪ V,
      0 ≤ (C root + ∑ e, L root e) + (∑ e, P root e) + (∑ e, T root e)) :
    0 ≤ ∑ e : Fin (k + 3) ↪ V, let root := (splitSample k 3 V e).1
      raw (Fintype.card ↥(Set.range root)ᶜ) (C root) (L root) (P root) (T root) (splitSample k 3 V e).2 := by
  classical
  let term (a : Σ root : Fin k ↪ V, Fin 3 ↪ ↥(Set.range root)ᶜ) :=
    raw (Fintype.card ↥(Set.range a.1)ᶜ) (C a.1) (L a.1) (P a.1) (T a.1) a.2
  change 0 ≤ ∑ e, term (splitSample k 3 V e)
  rw [(splitSample k 3 V).sum_comp term, Fintype.sum_sigma]
  apply sum_nonneg
  intro root _
  simp only [term]
  rw [sum_raw (C root) (L root) (P root) (T root)]
  exact mul_nonneg (Int.natCast_nonneg _) (positive root)

end Erdos23Catalogue.ThreeOutsideSampling
