import SmallFlagCodes

/-! Enumerate each unordered flag once when its code is invariant under relabeling. -/

namespace Erdos23Enumeration

open Finset

theorem flagCode_permute {k r : ℕ} (profiles : Fin r → Fin k → Bool)
    (A : AdjMatrix r) (p : Equiv.Perm (Fin r)) :
    flagCode (profiles ∘ p) (sample A p.toEmbedding) = flagCode profiles A := by
  let _ := sampleFintype (Fin r) r
  let all := (univ : Finset (Fin r ↪ Fin r))
  let score (e : Fin r ↪ Fin r) := orderedFlagCode (profiles ∘ e) (sample A e)
  let reindex := Equiv.embeddingCongr (Equiv.refl (Fin r)) p
  have full : all.map reindex.toEmbedding = all := by
    ext e
    simp only [all, mem_map, mem_univ, true_and, iff_true]
    exact ⟨reindex.symm e, reindex.apply_symm_apply e⟩
  let nonempty : all.Nonempty := ⟨Function.Embedding.refl _, mem_univ _⟩
  change all.inf' nonempty (score ∘ reindex.toEmbedding) = all.inf' nonempty score
  rw [Finset.inf'_comp_eq_map]
  let before : {s : Finset (Fin r ↪ Fin r) // s.Nonempty} :=
    ⟨all.map reindex.toEmbedding, map_nonempty.mpr nonempty⟩
  let after : {s : Finset (Fin r ↪ Fin r) // s.Nonempty} := ⟨all, nonempty⟩
  have equal : before = after := Subtype.ext full
  exact congrArg (fun s : {s : Finset (Fin r ↪ Fin r) // s.Nonempty} => s.1.inf' s.2 score) equal

section

variable {W : Type*} [Fintype W] [LinearOrder W] {r : ℕ}

/-- The possible vertex sets of a flag with `r` vertices. -/
def flagSubsets (W : Type*) [Fintype W] [DecidableEq W] (r : ℕ) : Finset (Finset W) :=
  (univ : Finset W).powersetCard r

private def flagSet (e : Fin r ↪ W) : Finset W := univ.map e

private theorem flagSet_mem (e : Fin r ↪ W) : flagSet e ∈ flagSubsets W r := by
  simp [flagSet, flagSubsets]

private def kernelSort (S : Finset W) : List W :=
  Quot.liftOn S.val (List.insertionSort (· ≤ ·)) (fun x y h => by
    have he := congrArg (fun a : Multiset W => Multiset.sort a (· ≤ ·)) (Quot.sound h)
    change List.mergeSort x ((· ≤ ·)) = List.mergeSort y ((· ≤ ·)) at he
    simpa only [List.mergeSort_eq_insertionSort] using he)

omit [Fintype W] in
private theorem kernelSort_eq (S : Finset W) : kernelSort S = S.sort := by
  rcases S with ⟨val, hnodup⟩
  revert hnodup
  refine Quot.inductionOn val ?_
  intro l hnodup
  exact (List.mergeSort_eq_insertionSort (r := (· ≤ ·)) l).symm

/-- Label a set of flag vertices in increasing order. -/
def sortedFlagSample (S : Finset W) (hs : S ∈ flagSubsets W r) : Fin r ↪ W := by
  have hsize := (mem_powersetCard.mp hs).2
  let atIndex (i : Fin r) := (kernelSort S)[i.val]'(by rw [kernelSort_eq, length_sort, hsize]; exact i.isLt)
  refine ⟨atIndex, ?_⟩
  have heq : atIndex = S.orderEmbOfFin hsize := by
    funext i
    have hs := (orderEmbOfFin_apply S hsize i).symm
    simpa only [atIndex, kernelSort_eq, Fin.getElem_fin] using hs
  rw [heq]
  exact (S.orderEmbOfFin hsize).injective

theorem sortedFlagSample_eq (S : Finset W) (hs : S ∈ flagSubsets W r) :
    sortedFlagSample S hs = (S.orderEmbOfFin (mem_powersetCard.mp hs).2).toEmbedding := by
  ext i
  have hsize := (mem_powersetCard.mp hs).2
  change (kernelSort S)[i.val]'(by rw [kernelSort_eq, length_sort, hsize]; exact i.isLt) =
    S.orderEmbOfFin hsize i
  simpa only [kernelSort_eq, Fin.getElem_fin] using (orderEmbOfFin_apply S hsize i).symm

private def fiberEquiv (S : Finset W) (hs : S.card = r) :
    {e : Fin r ↪ W // flagSet e = S} ≃ (Fin r ↪ S) where
  toFun e := ⟨fun i => ⟨e.1 i, (congrArg (fun T => e.1 i ∈ T) e.2).mp (mem_map.2 ⟨i, mem_univ _, rfl⟩)⟩,
    fun _ _ he => e.1.injective (congrArg Subtype.val he)⟩
  invFun e := by
    refine ⟨e.trans (Function.Embedding.subtype _), ?_⟩
    have hcard : (flagSet (e.trans (Function.Embedding.subtype _))).card = r := by
      simp [flagSet]
    have sub : flagSet (e.trans (Function.Embedding.subtype _)) ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.1 hx
      exact (e i).2
    exact eq_of_subset_of_card_le sub (by rw [hcard, hs])
  left_inv := fun e => Subtype.ext rfl
  right_inv := fun _ => rfl

/-- The sum of a permutation-invariant flag function is the sum over vertex
sets, multiplied by the number of orders of each set. -/
theorem sum_flagSubsets (f : (Fin r ↪ W) → ℤ)
    (invariant : ∀ (e : Fin r ↪ W) (p : Equiv.Perm (Fin r)), f (p.toEmbedding.trans e) = f e) :
    (∑ e, f e) = (r.factorial : ℤ) *
      ∑ s : flagSubsets W r, f (sortedFlagSample s.1 s.2) := by
  calc
    _ = ∑ s ∈ flagSubsets W r, ∑ e ∈ univ.filter (fun e => flagSet e = s), f e :=
      (sum_fiberwise_of_maps_to (fun e _ => flagSet_mem e) f).symm
    _ = ∑ s : flagSubsets W r, ∑ e ∈ univ.filter (fun e => flagSet e = s.1), f e :=
      (sum_coe_sort (flagSubsets W r) _).symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      let fiber := (univ : Finset (Fin r ↪ W)).filter (fun e => flagSet e = s.1)
      let canonical := sortedFlagSample s.1 s.2
      have hsize : s.1.card = r := (mem_powersetCard.mp s.2).2
      let iso := (s.1.orderIsoOfFin hsize).toEquiv
      have constant (e : Fin r ↪ W) (he : e ∈ fiber) : f e = f canonical := by
        let inside := fiberEquiv s.1 hsize ⟨e, (mem_filter.mp he).2⟩
        let p := (inside.trans iso.symm.toEmbedding).equivOfFiniteSelfEmbedding
        have hin : p.toEmbedding.trans canonical = e := by
          change p.toEmbedding.trans (sortedFlagSample s.1 s.2) = e
          rw [sortedFlagSample_eq]
          ext i
          change ((iso (iso.symm (inside i))) : W) = e i
          rw [iso.apply_symm_apply]
          rfl
        rw [← hin, invariant]
      have hcard : fiber.card = r.factorial := by
        rw [← Fintype.card_of_subtype (p := fun e : Fin r ↪ W => flagSet e = s.1) fiber (fun e => by simp [fiber]),
          Fintype.card_congr (fiberEquiv s.1 hsize), Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_coe, hsize, Nat.descFactorial_self]
      change ∑ e ∈ fiber, f e = _
      rw [sum_congr rfl constant, sum_const, nsmul_eq_mul, hcard]

theorem sum_flagSubsetPairs (f : (Fin r ↪ W) → (Fin r ↪ W) → ℤ)
    (left : ∀ (a b : Fin r ↪ W) (p : Equiv.Perm (Fin r)),
      f (p.toEmbedding.trans a) b = f a b)
    (right : ∀ (a b : Fin r ↪ W) (p : Equiv.Perm (Fin r)),
      f a (p.toEmbedding.trans b) = f a b) :
    (∑ a, ∑ b, f a b) = (r.factorial : ℤ) ^ 2 *
      ∑ a : flagSubsets W r, ∑ b : flagSubsets W r,
        f (sortedFlagSample a.1 a.2) (sortedFlagSample b.1 b.2) := by
  have outer := sum_flagSubsets (fun a => ∑ b, f a b) (fun a p => sum_congr rfl fun b _ => left a b p)
  have inner (a : Fin r ↪ W) := sum_flagSubsets (f a) (fun b p => right a b p)
  rw [outer]
  simp only [inner]
  rw [← mul_sum, ← mul_assoc, ← pow_two]

end

end Erdos23Enumeration








