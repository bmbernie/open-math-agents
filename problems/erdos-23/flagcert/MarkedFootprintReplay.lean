import IndependentFootprintReplay

/-! A root row may distinguish one vertex while remaining symmetric on the other roots. -/
namespace Erdos23Enumeration

open Finset

private theorem sum_permutations_marked {k : ℕ} (mark : Fin (k + 1))
    (f : Fin (k + 1) → ℤ) :
    (∑ p : Equiv.Perm (Fin (k + 1)), f (p mark)) = (k.factorial : ℤ) * ∑ i, f i := by
  classical
  let P := Equiv.Perm (Fin (k + 1))
  have independent (i : Fin (k + 1)) :
      (∑ p : P, f (p i)) = ∑ p : P, f (p mark) := by
    let changeMark : P := Equiv.swap mark i
    have he := Equiv.sum_comp (Equiv.mulRight changeMark) (fun p : P => f (p mark))
    calc
      _ = ∑ p : P, f ((p * changeMark) mark) := by
        apply sum_congr rfl
        intro p _
        change f (p i) = f (p (changeMark mark))
        rw [show changeMark mark = i from Equiv.swap_apply_left mark i]
      _ = _ := he
  have eq : ((k + 1 : ℕ) : ℤ) * (∑ p : P, f (p mark)) =
      ((k + 1).factorial : ℤ) * ∑ i, f i := by
    calc
      _ = ∑ i : Fin (k + 1), ∑ p : P, f (p i) := by
        simp [independent]
      _ = ∑ p : P, ∑ i : Fin (k + 1), f (p i) := sum_comm
      _ = ∑ _p : P, ∑ i : Fin (k + 1), f i := sum_congr rfl (fun p _ => Equiv.sum_comp p f)
      _ = _ := by simp [P, Fintype.card_perm]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc] at eq
  exact mul_left_cancel₀ (by positivity : ((k + 1 : ℕ) : ℤ) ≠ 0) eq

/-- Once the marked vertex is chosen, each independent footprint has exactly
`k!` ordered embeddings with that marked root. -/
theorem sum_edgelessFootprints_marked (A : AdjMatrix h) (k : ℕ) (mark : Fin (k + 1))
    (f : Finset (Fin h) → Fin h → ℤ) :
    (∑ r : MatchingRoot A (matrix (k + 1) 0), f (rootFootprint r.1) (r.1 mark)) =
      (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints A (k + 1), ∑ x ∈ U, f U x := by
  classical
  let P := matrix (k + 1) 0
  have zero (i j : Fin (k + 1)) : P i j = false := by
    simp [P, matrix, adj]
  have shaped (r : MatchingRoot A P) : rootFootprint r.1 ∈ edgelessFootprints A (k + 1) := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [rootFootprint]⟩, ?_⟩
    intro x hx y hy
    obtain ⟨i, rfl⟩ : ∃ i, r.1 i = x := by simpa [rootFootprint] using hx
    obtain ⟨j, rfl⟩ : ∃ j, r.1 j = y := by simpa [rootFootprint] using hy
    exact (r.2 i j).trans (zero i j)
  rw [← sum_fiberwise_of_maps_to (fun r _ => shaped r) (fun r => f (rootFootprint r.1) (r.1 mark)),
      mul_sum]
  apply sum_congr rfl
  intro U hU
  obtain ⟨hm, he⟩ := mem_filter.mp hU
  have size := (mem_powersetCard.mp hm).2
  let e := (U.orderEmbOfFin size).toEmbedding
  have matchRoot : Matches A P e := by
    intro i j
    rw [zero]
    exact he _ (U.orderEmbOfFin_mem size i) _ (U.orderEmbOfFin_mem size j)
  let r : MatchingRoot A P := ⟨e, matchRoot⟩
  have footprint : rootFootprint r.1 = U := U.map_orderEmbOfFin_univ size
  conv_lhs =>
    arg 1
    rw [← footprint]
  rw [sum_root_fiber r]
  have y (p : RootAutomorphism P) : rootFootprint (actRoot r p).1 = U :=
    (rootFootprint_eq_iff _ _).2 ((rootAutomorphismEquiv r.2 p).2.2) |>.trans footprint
  simp only [y]
  let iso : RootAutomorphism P ≃ Equiv.Perm (Fin (k + 1)) :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, by simp [Matches, zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let w (i : Fin (k + 1)) := f U (e i)
  change (∑ p : RootAutomorphism P, w (iso p mark)) = _
  have wsum : (∑ i, w i) = ∑ x ∈ U, f U x := by
    conv_rhs =>
      arg 1
      rw [← footprint]
    simp only [rootFootprint, sum_map, w]
    rfl
  calc
    _ = ∑ p : Equiv.Perm (Fin (k + 1)), w (p mark) :=
      Equiv.sum_comp iso (fun p => w (p mark))
    _ = _ := by rw [sum_permutations_marked mark w, wsum]

structure MarkedOutsideKey where
  sizes : TwoOutsideKey
  leftMarked : Bool
  rightMarked : Bool

def compressMarkedKey (position : Fin k) (key : TwoOutsideKey) : MarkedOutsideKey :=
  ⟨compressTwoKey k key, key.left.testBit position.val, key.right.testBit position.val⟩

def markedFootprintKey (A : AdjMatrix h) (U : Finset (Fin h)) (mark : Fin h) : MarkedOutsideKey :=
  let sizes := footprintTwoKey A U
  match (List.finRange h).filter (fun x => x ∉ U) with
  | x :: y :: _ => ⟨sizes, A mark x, A mark y⟩
  | _ => ⟨sizes, false, false⟩

theorem compressMarkedKey_eq (A : AdjMatrix h) (e : Fin k ↪ Fin h) (position : Fin k) :
    compressMarkedKey position (twoOutsideKey A (List.ofFn e)) =
      markedFootprintKey A (rootFootprint e) (e position) := by
  have outs : compactOutside (List.ofFn e) =
      (List.finRange h).filter (fun x => !decide (x ∈ rootFootprint e)) := by
    unfold compactOutside
    congr 1
    funext x
    simp [rootFootprint, List.mem_ofFn']
  have marked (x : Fin h) :
      (compactProfileCode A (List.ofFn e) x).testBit position.val = A (e position) x := by
    simp [compactProfileCode_ofFn, profileCode, testBit_encodeMask, rootProfile, position.isLt]
  unfold compressMarkedKey
  rw [compressTwoKey_eq]
  unfold markedFootprintKey twoOutsideKey
  rw [outs]
  simp only [decide_not]
  generalize (List.finRange h).filter (fun x => !decide (x ∈ rootFootprint e)) = ext
  cases ext with
  | nil => simp
  | cons x tail => cases tail <;> simp [marked]

theorem score_pair_edgeless_marked_eq {n k lo hi : ℕ} (B : AdjMatrix (k + 3))
    (position : Fin (k + 1)) (rows : List (ℕ × PairScoredRow n (k + 1) lo hi 0))
    (source : RootSource B (k + 1) 0) (score : MarkedOutsideKey → ℤ)
    (checked : ∀ key : TwoOutsideKey, key.left < 2 ^ (k + 1) → key.right < 2 ^ (k + 1) →
      (rows.map fun (w, r) => (w : ℤ) * r.evaluate key).sum =
        score (compressMarkedKey position key)) :
    (EvaluatedRootGroup.prunedPair 0 rows).evaluate B source =
      (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints B (k + 1),
        ∑ x ∈ U, score (markedFootprintKey B U x) := by
  simp only [EvaluatedRootGroup.prunedPair, aggregateByKey_eq, List.map_map, degreePrunedRoots_eq,
    packedMatrix_eq]
  rw [sum_compactRootLists, ← sum_edgelessFootprints_marked B k position]
  rw [Subsingleton.elim (matchingFintype B (k + 1) (matrix (k + 1) 0))
    (inferInstance : Fintype (MatchingRoot B (matrix (k + 1) 0)))]
  apply sum_congr (Finset.ext fun e => by simp)
  intro e _
  simp only [Function.comp_apply]
  have finite (x : Fin (k + 3)) : compactProfileCode B (List.ofFn e.1) x < 2 ^ (k + 1) := by
    rw [compactProfileCode_ofFn]
    exact encodeMask_lt _ _
  obtain ⟨x, y, out, _⟩ := compactOutside_pair e.1
  rw [← compressMarkedKey_eq, checked]
  · simpa only [twoOutsideKey, out] using finite x
  · simpa only [twoOutsideKey, out] using finite y

end Erdos23Enumeration





