import PinnedLocalSampling

/-! Conditional products of affine degree bounds sampled with two outside vertices. -/

namespace Erdos23Catalogue.DegreeProductRows

open Erdos23Enumeration Erdos23Finite Finset PinnedLocalSampling

private def hit {k : ℕ} (i : Fin k) (p : Fin k → Bool) : ℤ := if p i then 1 else 0

private theorem degree_inside_add_outside {n k : ℕ} (A : AdjMatrix n)
    (root : Fin k ↪ Fin n) (i : Fin k) :
    (degree (sample A root) i : ℤ) +
      (∑ x : ↥(Set.range root)ᶜ, hit i (rootProfile A root x.1)) = degree A (root i) := by
  classical
  let f (x : Fin n) : ℤ := hit i (rootProfile A root x)
  let R : Finset (Fin n) := univ.map root
  let matchOutside : ↥(Set.range root)ᶜ ≃ ↥(Rᶜ) :=
    Equiv.subtypeEquivProp (by ext x; simp [R])
  have hInside : (degree (sample A root) i : ℤ) = ∑ j, f (root j) := by
    simp only [degree, Nat.cast_sum]
    exact sum_congr rfl fun j _ => by
      cases hij : A (root i) (root j) <;> simp [f, hit, rootProfile, sample, hij]
  have hOutside : (∑ x : ↥(Set.range root)ᶜ, hit i (rootProfile A root x.1)) =
      ∑ x ∈ Rᶜ, f x :=
    (matchOutside.sum_comp (fun x => f x.1)).trans (sum_coe_sort _ _)
  have hSum : (∑ j, f (root j)) + ∑ x ∈ Rᶜ, f x = ∑ x, f x := by
    simpa only [R, sum_map, union_compl] using
      (sum_union (f := f) (disjoint_compl_right : Disjoint R Rᶜ)).symm
  rw [hInside, hOutside, hSum, degree, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by
    cases hij : A (root i) j <;> simp [f, hit, rootProfile, hij]

/-- Weight for the product `(a dᵢ + b) (c dⱼ + d)` in a specified root pattern. -/
def productRaw {k : ℕ} (n word : ℕ) (i j : Fin (k + 1)) (di dj : ℕ) (a b c d : ℤ) :
    AdjMatrix (k + 3) → ℤ :=
  let si := a * di + b
  let sj := c * dj + d
  let fi (p : Fin (k + 1) → Bool) := a * hit i p
  let fj (p : Fin (k + 1) → Bool) := c * hit j p
  raw n word (si * sj) (fun p => si * fj p + sj * fi p + fi p * fj p) (fun p q _ => fi p * fj q)

theorem sum_productRaw_nonnegative {n k : ℕ} (fit : k + 3 ≤ n) (A : AdjMatrix n)
    (word : ℕ) (i j : Fin (k + 1)) (di dj : ℕ) (a b c d : ℤ)
    (rootDegrees : ∀ B : AdjMatrix (k + 1), rootMatches word B → degree B i = di ∧ degree B j = dj)
    (lower : ∀ root : Fin (k + 1) ↪ Fin n,
      0 ≤ (a * (degree A (root i) : ℤ) + b) * (c * (degree A (root j) : ℤ) + d)) :
    0 ≤ ∑ e : Fin (k + 3) ↪ Fin n, productRaw n word i j di dj a b c d (sample A e) := by
  classical
  unfold productRaw
  apply sum_nonnegative fit A
  intro root hr
  obtain ⟨ri, rj⟩ := rootDegrees _ hr
  have hdi := degree_inside_add_outside A root i
  have hdj := degree_inside_add_outside A root j
  rw [ri] at hdi
  rw [rj] at hdj
  rw [ambient_product, ← mul_sum, ← mul_sum]
  have norm (a b c d : ℤ) : a * b + c + a * d = a * (b + d) + c := by ring
  rw [norm, norm, hdi, hdj]
  exact lower root

end Erdos23Catalogue.DegreeProductRows
