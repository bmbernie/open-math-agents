import FiniteFlagMoments

/-! Reindex a finite moment average by pairs of its two flags. -/

namespace Erdos23Finite

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}

/-- Number of distinct vertices used by the two flags. -/
def flagUnionSize (a b : Fin r ↪ W) : ℕ :=
  ((univ.map a) ∪ (univ.map b)).card

omit [Fintype W] in
private theorem flagUnionSize_merge (p : Overlap (Fin r) (Fin r)) [Fintype (Fresh p)]
    (e : (Fin r ⊕ Fresh p) ↪ W) :
    flagUnionSize (Function.Embedding.inl.trans e) ((overlapRight p).trans e) =
      Fintype.card (Fin r ⊕ Fresh p) := by
  have merged : (univ.map (Function.Embedding.inl.trans e)) ∪
      (univ.map ((overlapRight p).trans e)) = univ.map e := by
    ext x
    simp only [mem_union, mem_map, mem_univ, true_and, Function.Embedding.trans_apply]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨.inl a, rfl⟩
      · exact ⟨overlapRight p b, rfl⟩
    · rintro ⟨a | b, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨b.1, by rw [overlapRight_fresh p b]⟩
  rw [flagUnionSize, merged, card_map, card_univ]

/-- After averaging over the outer positions, the contribution of a pair of
flags depends only on the size of their union and their two flag weights. -/
theorem sum_weightedOverlap_eq_pairs {h : ℕ}
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (score : (Fin r ↪ W) → ℤ) (weight : ℕ → ℤ) :
    (∑ outer : Fin h ↪ W, ∑ p : Overlap (Fin r) (Fin r),
      weight (Fintype.card (Fin r ⊕ Fresh p)) * overlapProduct score p (positions p) outer) =
    ∑ a : Fin r ↪ W, ∑ b : Fin r ↪ W, weight (flagUnionSize a b) *
      ((Fintype.card W - flagUnionSize a b).descFactorial (h - flagUnionSize a b) : ℤ) *
      (score a * score b) := by
  classical
  let factor (u : ℕ) : ℤ := weight u * ((Fintype.card W - u).descFactorial (h - u) : ℤ)
  let term (p : Σ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ W) : ℤ :=
    factor (Fintype.card (Fin r ⊕ Fresh p.1)) *
      (score (Function.Embedding.inl.trans p.2) * score ((overlapRight p.1).trans p.2))
  let pairTerm (ab : (Fin r ↪ W) × (Fin r ↪ W)) : ℤ :=
    factor (flagUnionSize ab.1 ab.2) * (score ab.1 * score ab.2)
  rw [sum_comm]
  calc
    _ = ∑ p : Overlap (Fin r) (Fin r), ∑ e : (Fin r ⊕ Fresh p) ↪ W, term ⟨p, e⟩ := by
      apply sum_congr rfl
      intro p _
      unfold overlapProduct
      rw [← mul_sum, sum_restrictEmbedding (positions p)
        (fun e => score (Function.Embedding.inl.trans e) * score ((overlapRight p).trans e))]
      simp only [term, factor, Fintype.card_fin, mul_sum, mul_assoc]
    _ = ∑ p, term p := (Fintype.sum_sigma term).symm
    _ = ∑ ab, pairTerm ab := by
      rw [← (samplePairEquiv (V := W) (α := Fin r) (β := Fin r)).sum_comp pairTerm]
      apply sum_congr rfl
      rintro ⟨p, e⟩ _
      change factor (Fintype.card (Fin r ⊕ Fresh p)) * _ =
        factor (flagUnionSize (Function.Embedding.inl.trans e) ((overlapRight p).trans e)) *
          (score (Function.Embedding.inl.trans e) * score ((overlapRight p).trans e))
      rw [flagUnionSize_merge]
    _ = _ := Fintype.sum_prod_type pairTerm

end Erdos23Finite
