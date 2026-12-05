import FiniteHostFlags

/-! Sample outside a fixed, labeled induced subgraph. -/

namespace Erdos23Catalogue.AnchoredSampling

open Finset Erdos23Enumeration Erdos23Finite
open scoped Classical

noncomputable def append {V : Type*} {k r : ℕ} (root : Fin k ↪ V)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) : Fin (k + r) ↪ V :=
  (splitSample k r V).symm ⟨root, outer⟩

@[simp] theorem append_left {V : Type*} {k r : ℕ} (root : Fin k ↪ V)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) (i : Fin k) :
    append root outer (Fin.castAdd r i) = root i := by
  have h := (splitSample k r V).apply_symm_apply ⟨root, outer⟩
  simpa only [append, splitSample_fst, Function.Embedding.trans_apply, Fin.castAddEmb_apply] using
    congrArg (fun a : Σ root : Fin k ↪ V, Fin r ↪ ↥(Set.range root)ᶜ => a.1 i) h

@[simp] theorem append_right {V : Type*} {k r : ℕ} (root : Fin k ↪ V)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) (i : Fin r) :
    append root outer (Fin.natAdd k i) = (outer i).1 := by
  have h := (splitSample k r V).apply_symm_apply ⟨root, outer⟩
  have value := congrArg (fun a : Σ root : Fin k ↪ V, Fin r ↪ ↥(Set.range root)ᶜ => (a.2 i).1) h
  simpa only [splitSample_snd_val, append] using value

/-- Keep the prefix and restrict only the outside positions. -/
def padSuffix {k r s : ℕ} (pos : Fin r ↪ Fin s) : Fin (k + r) ↪ Fin (k + s) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin k)).sumMap pos).trans finSumFinEquiv.toEmbedding)

@[simp] theorem padSuffix_left {k r s : ℕ} (pos : Fin r ↪ Fin s) (i : Fin k) :
    padSuffix pos (Fin.castAdd r i) = Fin.castAdd s i := by
  simp [padSuffix, Function.Embedding.sumMap]

@[simp] theorem padSuffix_right {k r s : ℕ} (pos : Fin r ↪ Fin s) (i : Fin r) :
    padSuffix pos (Fin.natAdd k i) = Fin.natAdd k (pos i) := by
  simp [padSuffix, Function.Embedding.sumMap]

theorem padSuffix_append {V : Type*} {k r s : ℕ} (root : Fin k ↪ V)
    (outer : Fin s ↪ ↥(Set.range root)ᶜ) (pos : Fin r ↪ Fin s) :
    (padSuffix pos).trans (append root outer) = append root (pos.trans outer) := by
  ext i
  obtain ⟨split, rfl⟩ := finSumFinEquiv.surjective i
  cases split <;> simp

/-- Taking the complement of the chosen outside roots agrees with taking the
complement of the entire enlarged root in the ambient graph. -/
noncomputable def outsideAppendEquiv {V : Type*} {k r : ℕ} (root : Fin k ↪ V)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) :
    ↥(Set.range outer)ᶜ ≃ ↥(Set.range (append root outer))ᶜ where
  toFun x := ⟨x.1.1, by
    rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => exact x.1.2 ⟨j, by simpa using hi⟩
    | inr j => exact x.2 ⟨j, Subtype.ext (by simpa using hi)⟩⟩
  invFun x := by
    let y : ↥(Set.range root)ᶜ := ⟨x.1, by
      rintro ⟨i, hi⟩
      exact x.2 ⟨Fin.castAdd r i, by simpa using hi⟩⟩
    exact ⟨y, by
      rintro ⟨i, hi⟩
      exact x.2 ⟨Fin.natAdd k i, by simpa using congrArg Subtype.val hi⟩⟩
  left_inv x := rfl
  right_inv x := rfl

@[simp] theorem outsideAppendEquiv_apply_val {V : Type*} {k r : ℕ} (root : Fin k ↪ V)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) (x : ↥(Set.range outer)ᶜ) :
    (outsideAppendEquiv root outer x).1 = x.1.1 := rfl

def associateSuffix (k r s : ℕ) : Fin (k + (r + s)) ↪ Fin ((k + r) + s) :=
  Fin.castLEEmb (by omega)

theorem append_append {V : Type*} {k r s : ℕ} (root : Fin k ↪ V)
    (middle : Fin r ↪ ↥(Set.range root)ᶜ)
    (outer : Fin s ↪ ↥(Set.range middle)ᶜ) :
    append root (append middle outer) =
      (associateSuffix k r s).trans
        (append (append root middle) (outer.trans (outsideAppendEquiv root middle).toEmbedding)) := by
  ext i
  simp only [Function.Embedding.trans_apply]
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    have hc : associateSuffix k r s (Fin.castAdd (r + s) j) =
        Fin.castAdd s (Fin.castAdd r j) := Fin.ext rfl
    simp only [finSumFinEquiv_apply_left]
    rw [append_left, hc, append_left, append_left]
  | inr j =>
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
    cases a with
    | inl a =>
      have hc : associateSuffix k r s (Fin.natAdd k (Fin.castAdd s a)) =
          Fin.castAdd s (Fin.natAdd k a) := Fin.ext rfl
      simp only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
      rw [append_right, append_left, hc, append_left, append_right]
    | inr a =>
      have hc : associateSuffix k r s (Fin.natAdd k (Fin.natAdd r a)) =
          Fin.natAdd (k + r) a := Fin.ext (by simp [associateSuffix, Nat.add_assoc])
      simp only [finSumFinEquiv_apply_right]
      rw [append_right, append_right, hc, append_right]
      rfl

noncomputable def take {n k r : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (outer : Fin r ↪ ↥(Set.range root)ᶜ) : AdjMatrix (k + r) :=
  sample A (append root outer)

@[simp] theorem sample_take {n k r s : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (outer : Fin s ↪ ↥(Set.range root)ᶜ) (pos : Fin r ↪ Fin s) :
    sample (take A root outer) (padSuffix pos) = take A root (pos.trans outer) := by
  rw [take, sample_sample, padSuffix_append]
  rfl

/-- Lift a supported anchored row by summing all its placements among the
outside positions of a larger sample. -/
noncomputable def lift {k r s : ℕ} (score : AdjMatrix (k + r) → ℤ) (B : AdjMatrix (k + s)) : ℤ :=
  ∑ pos : Fin r ↪ Fin s, score (sample B (padSuffix pos))

theorem sum_lift_nonnegative {n k r s : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (score : AdjMatrix (k + r) → ℤ)
    (base : 0 ≤ ∑ outer : Fin r ↪ ↥(Set.range root)ᶜ, score (take A root outer)) :
    0 ≤ ∑ outer : Fin s ↪ ↥(Set.range root)ᶜ, lift score (take A root outer) := by
  classical
  simp only [lift, sample_take]
  rw [sum_comm]
  apply sum_nonneg
  intro pos _
  rw [sum_restrictEmbedding pos (fun outer => score (take A root outer))]
  exact mul_nonneg (Int.natCast_nonneg _) base

end Erdos23Catalogue.AnchoredSampling
