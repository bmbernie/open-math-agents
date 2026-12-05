
import DegreePrunedRootReplay
import CompactRootOrbit
import Mathlib.Data.Finset.Sort

namespace Erdos23Enumeration

open Finset

def edgelessFootprints (A : AdjMatrix h) (k : ℕ) : Finset (Finset (Fin h)) :=
  ((univ : Finset (Fin h)).powersetCard k).filter fun U =>
    ∀ x ∈ U, ∀ y ∈ U, A x y = false

private theorem matrix_zero (k : ℕ) (i j : Fin k) : matrix k 0 i j = false := by
  simp [matrix, adj]

private theorem card_emptyAutomorphisms (k : ℕ) :
    Fintype.card (RootAutomorphism (matrix k 0)) = k.factorial := by
  let iso : RootAutomorphism (matrix k 0) ≃ Equiv.Perm (Fin k) :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, by simp [Matches, matrix_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr iso, Fintype.card_perm, Fintype.card_fin]

private theorem rootFootprint_mem (e : Fin k ↪ Fin h) (x : Fin h) :
    x ∈ rootFootprint e ↔ ∃ i, e i = x := by
  simp [rootFootprint]

theorem sum_edgelessFootprints (A : AdjMatrix h) (k : ℕ) (f : Finset (Fin h) → ℤ) :
    (∑ r : MatchingRoot A (matrix k 0), f (rootFootprint r.1)) =
      (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints A k, f U := by
  classical
  let P := matrix k 0
  have shaped (r : MatchingRoot A P) : rootFootprint r.1 ∈ edgelessFootprints A k := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [rootFootprint]⟩, ?_⟩
    intro x hx y hy
    obtain ⟨i, rfl⟩ := (rootFootprint_mem r.1 x).mp hx
    obtain ⟨j, rfl⟩ := (rootFootprint_mem r.1 y).mp hy
    exact (r.2 i j).trans (matrix_zero k i j)
  rw [← sum_fiberwise_of_maps_to (fun r _ => shaped r) (fun r => f (rootFootprint r.1)),
      mul_sum]
  apply sum_congr rfl
  intro U hU
  obtain ⟨hm, he⟩ := mem_filter.mp hU
  have size := (mem_powersetCard.mp hm).2
  let e := (U.orderEmbOfFin size).toEmbedding
  have matchRoot : Matches A P e := by
    intro i j
    change A (e i) (e j) = matrix k 0 i j
    rw [matrix_zero]
    exact he _ (U.orderEmbOfFin_mem size i) _ (U.orderEmbOfFin_mem size j)
  let r : MatchingRoot A P := ⟨e, matchRoot⟩
  have footprint : rootFootprint r.1 = U := U.map_orderEmbOfFin_univ size
  conv_lhs =>
    arg 1
    rw [← footprint]
  rw [sum_root_fiber r]
  have y (p : RootAutomorphism P) : rootFootprint (actRoot r p).1 = U :=
    (rootFootprint_eq_iff _ _).2 ((rootAutomorphismEquiv r.2 p).2.2) |>.trans footprint
  calc
    (∑ p : RootAutomorphism P, f (rootFootprint (actRoot r p).1)) = ∑ _p : RootAutomorphism P, f U :=
      sum_congr rfl fun p _ => congrArg f (y p)
    _ = (k.factorial : ℤ) * f U := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change ((Fintype.card (RootAutomorphism (matrix k 0)) : ℕ) : ℤ) * f U = _
      rw [card_emptyAutomorphisms]

def footprintTwoKey (A : AdjMatrix h) (U : Finset (Fin h)) : TwoOutsideKey :=
  match (List.finRange h).filter (fun x => x ∉ U) with
  | x :: y :: _ =>
      ⟨(U.filter fun u => A u x = true).card, (U.filter fun u => A u y = true).card, A x y, A y x⟩
  | _ => ⟨0, 0, false, false⟩

def compressTwoKey (k : ℕ) (key : TwoOutsideKey) : TwoOutsideKey :=
  ⟨(univ.filter fun i : Fin k => key.left.testBit i.val).card,
    (univ.filter fun i : Fin k => key.right.testBit i.val).card, key.forward, key.backward⟩

theorem compressTwoKey_eq (A : AdjMatrix h) (e : Fin k ↪ Fin h) :
    compressTwoKey k (twoOutsideKey A (List.ofFn e)) = footprintTwoKey A (rootFootprint e) := by
  have outs : compactOutside (List.ofFn e) =
      (List.finRange h).filter (fun x => !decide (x ∈ rootFootprint e)) := by
    unfold compactOutside
    congr 1
    funext x
    simp [rootFootprint_mem, List.mem_ofFn']
  have weight (x : Fin h) :
      (univ.filter fun i : Fin k => (compactProfileCode A (List.ofFn e) x).testBit i.val).card =
        ((rootFootprint e).filter fun u => A u x = true).card := by
    simp only [compactProfileCode_ofFn, profileCode, testBit_encodeMask, rootProfile, Fin.isLt,
      decide_true, Bool.true_and]
    rw [rootFootprint, filter_map, card_map]; simp
  rw [twoOutsideKey, outs, footprintTwoKey]
  split <;> simp [compressTwoKey, *]

theorem score_pair_edgeless_eq {n k lo hi : ℕ} (B : AdjMatrix (k + 2))
    (rows : List (ℕ × PairScoredRow n k lo hi 0)) (source : RootSource B k 0)
    (score : TwoOutsideKey → ℤ)
    (checked : ∀ key : TwoOutsideKey, key.left < 2 ^ k → key.right < 2 ^ k →
      (rows.map fun (w, r) => (w : ℤ) * r.evaluate key).sum = score (compressTwoKey k key)) :
    (EvaluatedRootGroup.prunedPair 0 rows).evaluate B source =
      (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints B k, score (footprintTwoKey B U) := by
  simp only [EvaluatedRootGroup.prunedPair, aggregateByKey_eq, List.map_map, degreePrunedRoots_eq,
    packedMatrix_eq]
  rw [sum_compactRootLists, ← sum_edgelessFootprints]
  rw [Subsingleton.elim (matchingFintype B k (matrix k 0))
    (inferInstance : Fintype (MatchingRoot B (matrix k 0)))]
  apply sum_congr (Finset.ext fun e => by simp)
  intro e _
  simp only [Function.comp_apply]
  have finite (x : Fin (k + 2)) : compactProfileCode B (List.ofFn e.1) x < 2 ^ k := by
    rw [compactProfileCode_ofFn]
    exact encodeMask_lt _ _
  obtain ⟨x, y, out, _⟩ := compactOutside_pair e.1
  rw [← compressTwoKey_eq, checked]
  · simp [twoOutsideKey, out, finite]
  · simp [twoOutsideKey, out, finite]

end Erdos23Enumeration





