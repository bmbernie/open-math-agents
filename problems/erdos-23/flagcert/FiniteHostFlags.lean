import FiniteFlagRows
import FiniteFlagMoments
import SampledScore

/-! Host-local flag rows and their lift from a root sample to a fixed host order. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

/-- Evaluate a row in the designated coordinates of the host sample. -/
def hostLift {h s : ℕ} (positions : Fin s ↪ Fin h) (score : AdjMatrix s → ℤ)
    (host : AdjMatrix h) : ℤ :=
  score (sample host positions)

theorem sample_sample {n h s : ℕ} (A : AdjMatrix n) (outer : Fin h ↪ Fin n)
    (inner : Fin s ↪ Fin h) :
    sample (sample A outer) inner = sample A (inner.trans outer) := rfl

theorem sum_hostLift {n h s : ℕ} (A : AdjMatrix n)
    (positions : Fin s ↪ Fin h) (score : AdjMatrix s → ℤ) :
    (∑ e : Fin h ↪ Fin n, hostLift positions score (sample A e)) =
      ((n - s).descFactorial (h - s) : ℤ) * ∑ e : Fin s ↪ Fin n, score (sample A e) := by
  simpa only [hostLift, sample_sample, Fintype.card_fin] using
    sum_restrictEmbedding positions (fun e => score (sample A e))

theorem sum_hostLift_nonneg {n h s : ℕ} (A : AdjMatrix n)
    (positions : Fin s ↪ Fin h) (score : AdjMatrix s → ℤ)
    (hscore : 0 ≤ ∑ e : Fin s ↪ Fin n, score (sample A e)) :
    0 ≤ ∑ e : Fin h ↪ Fin n, hostLift positions score (sample A e) := by
  rw [sum_hostLift]
  exact mul_nonneg (Int.natCast_nonneg _) hscore

/-- The adjacency pattern from the root to a vertex. -/
def rootProfile {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (x : Fin n) : Fin k → Bool :=
  fun i => A (root i) x

theorem rootProfile_sample {n h k : ℕ} (A : AdjMatrix n) (outer : Fin h ↪ Fin n)
    (root : Fin k ↪ Fin h) (x : Fin h) :
    rootProfile (sample A outer) root x = rootProfile A (root.trans outer) (outer x) := rfl

/-- The integral edge indicator with a chosen sign. -/
def adjWeight {n : ℕ} (A : AdjMatrix n) (sign : ℤ) (x y : Fin n) : ℤ :=
  if A x y then sign else 0

private theorem adjWeight_symm {n : ℕ} {A : AdjMatrix n} (hA : Symmetric A)
    (sign : ℤ) (i j : Fin n) : adjWeight A sign i j = adjWeight A sign j i := by
  simp only [adjWeight, hA i j]

private theorem adjWeight_diag {n : ℕ} {A : AdjMatrix n} (hA : Loopless A)
    (sign : ℤ) (i : Fin n) : adjWeight A sign i i = 0 := by
  simp [adjWeight, hA i]

/-- The root-conditional lower bound on the edge count, or its negation. -/
def conditionedEdges {k : ℕ} (n : ℕ) (pattern : AdjMatrix k → Prop)
    [DecidablePred pattern] (sign threshold : ℤ) (H : AdjMatrix (k + 2)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k)
  if pattern (sample H root) then
    sampleCut ((n - k : ℕ) : ℤ) threshold (adjWeight H sign)
      root (Fin.natAdd k 0) (Fin.natAdd k 1)
  else 0

theorem sum_conditionedEdges_nonneg {n k : ℕ} {A : AdjMatrix n}
    (hSymm : Symmetric A) (hLoopless : Loopless A)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern] (sign threshold : ℤ)
    (hlower : threshold ≤ ∑ i, ∑ j, adjWeight A sign i j) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n, conditionedEdges n pattern sign threshold (sample A e) := by
  let selectRoot (root : Fin k ↪ Fin n) := pattern (sample A root)
  let _ : DecidablePred selectRoot := fun root => inferInstanceAs (Decidable (pattern (sample A root)))
  have h := sum_sampleCut_nonneg selectRoot threshold (fun _ => adjWeight A sign)
      (fun _ => adjWeight_symm hSymm sign) (fun _ => adjWeight_diag hLoopless sign)
      (fun _ _ => hlower)
  convert h using 1
  apply sum_congr rfl
  intro e _
  simp only [conditionedEdges, selectRoot, sample_sample, sampleCut, adjWeight, sample,
    Function.Embedding.trans_apply, Fintype.card_fin]
  by_cases hp : pattern (sample A ((Fin.castAddEmb 2).trans e)) <;> simp only [hp, if_true, if_false]
  congr

/-- A root-conditional row with contributions depending on a single adjacency profile. -/
def conditionedLinear {k : ℕ} (n : ℕ) (pattern : AdjMatrix k → Prop)
    [DecidablePred pattern] (constant : ℤ) (contribution : (Fin k → Bool) → ℤ)
    (H : AdjMatrix (k + 1)) : ℤ :=
  let root := Fin.castAddEmb 1 (n := k)
  if pattern (sample H root) then
    sampleLinear ((n - k : ℕ) : ℤ) (fun _ => constant)
      (fun r x => contribution (rootProfile H r x)) root (Fin.natAdd k 0)
  else 0

theorem sum_conditionedLinear_nonneg {n k : ℕ} (A : AdjMatrix n)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (constant : ℤ) (contribution : (Fin k → Bool) → ℤ)
    (hrow : ∀ root : Fin k ↪ Fin n, pattern (sample A root) →
      0 ≤ constant + ∑ x, contribution (rootProfile A root x)) :
    0 ≤ ∑ e : Fin (k + 1) ↪ Fin n,
      conditionedLinear n pattern constant contribution (sample A e) := by
  let selectRoot (root : Fin k ↪ Fin n) := pattern (sample A root)
  let _ : DecidablePred selectRoot := fun root => inferInstanceAs (Decidable (pattern (sample A root)))
  have h := sum_sampleLinear_nonneg selectRoot (fun _ => constant)
      (fun root x => contribution (rootProfile A root x)) hrow
  convert h using 1
  apply sum_congr rfl
  intro e _
  simp only [conditionedLinear, selectRoot, sample_sample, sampleLinear, rootProfile_sample,
    Function.Embedding.trans_apply, Fintype.card_fin]
  by_cases hp : pattern (sample A ((Fin.castAddEmb 1).trans e)) <;> simp only [hp, if_true, if_false]

private theorem rootDegree_as_sum {n k : ℕ} (A : AdjMatrix n)
    (root : Fin k ↪ Fin n) (i : Fin k) :
    (degree A (root i) : ℤ) = ∑ x, if rootProfile A root x i then (1 : ℤ) else 0 := by
  unfold degree rootProfile
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases A (root i) x <;> rfl

/-- Conditional bound on the degree of a labeled root vertex. -/
theorem sum_conditionedDegreeUpper_nonneg {n k : ℕ} (A : AdjMatrix n)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (i : Fin k) (cap : ℕ) (hdegree : ∀ x, degree A x ≤ cap) :
    0 ≤ ∑ e : Fin (k + 1) ↪ Fin n,
      conditionedLinear n pattern cap (fun p => -(if p i then (1 : ℤ) else 0)) (sample A e) := by
  apply sum_conditionedLinear_nonneg
  intro root _
  rw [sum_neg_distrib, ← rootDegree_as_sum, ← sub_eq_add_neg]
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (hdegree (root i)))

/-- Conditional degree-sum bound on an edge of the labeled root graph. -/
theorem sum_conditionedEdgeDegreeUpper_nonneg {n k : ℕ} (A : AdjMatrix n)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (i j : Fin k) (cap : ℕ) (rootEdge : ∀ H, pattern H → H i j = true)
    (hdegree : ∀ x y, A x y = true → degree A x + degree A y ≤ cap) :
    0 ≤ ∑ e : Fin (k + 1) ↪ Fin n,
      conditionedLinear n pattern cap
        (fun p => -((if p i then (1 : ℤ) else 0) + (if p j then (1 : ℤ) else 0))) (sample A e) := by
  apply sum_conditionedLinear_nonneg
  intro root hr
  rw [sum_neg_distrib, sum_add_distrib, ← rootDegree_as_sum, ← rootDegree_as_sum,
    ← sub_eq_add_neg, ← Int.natCast_add]
  exact sub_nonneg.mpr (Int.ofNat_le.mpr (hdegree (root i) (root j) (rootEdge (sample A root) hr)))

/-- Color host vertices directly by their index or their root adjacency profile. -/
def hostColor {k r : ℕ} (rootColor : Fin k → Bool)
    (profileColor : (Fin k → Bool) → Option Bool) (H : AdjMatrix (k + r))
    (x : Fin (k + r)) : Option Bool :=
  if h : x.val < k then some (rootColor ⟨x.val, h⟩)
  else profileColor (rootProfile H (Fin.castAddEmb r) x)

private noncomputable def graphColor {n k : ℕ} (rootColor : Fin k → Bool)
    (profileColor : (Fin k → Bool) → Option Bool) (A : AdjMatrix n)
    (root : Fin k ↪ Fin n) (x : Fin n) : Option Bool := by
  classical
  exact if h : ∃ i, root i = x then some (rootColor (Classical.choose h))
    else profileColor (rootProfile A root x)

private theorem host_to_graph_color {n k r : ℕ} (rootColor : Fin k → Bool)
    (profileColor : (Fin k → Bool) → Option Bool) (A : AdjMatrix n)
    (e : Fin (k + r) ↪ Fin n) (x : Fin (k + r)) :
    graphColor rootColor profileColor A ((Fin.castAddEmb r).trans e) (e x) =
      hostColor rootColor profileColor (sample A e) x := by
  classical
  unfold graphColor hostColor
  by_cases hx : x.val < k
  · have hei : (Fin.castAddEmb r) (⟨x.val, hx⟩ : Fin k) = x := Fin.ext rfl
    have h : ∃ i, ((Fin.castAddEmb r).trans e) i = e x := ⟨_, congrArg e hei⟩
    rw [dif_pos h, dif_pos hx]
    congr 2
    exact (Fin.castAddEmb r).injective
      ((e.injective (Classical.choose_spec h)).trans hei.symm)
  · have h : ¬ ∃ i, ((Fin.castAddEmb r).trans e) i = e x := by
      rintro ⟨i, hi⟩
      exact hx ((e.injective hi) ▸ i.isLt)
    rw [dif_neg h, dif_neg hx]
    rfl

/-- The integer score for an expected cut conditioned on a labeled root type.
Using doubled adjacency lets independent fair coins remain integral. -/
def conditionedExpectedCut {k : ℕ} (n : ℕ) (pattern : AdjMatrix k → Prop)
    [DecidablePred pattern] (rootColor : Fin k → Bool)
    (profileColor : (Fin k → Bool) → Option Bool) (threshold : ℤ)
    (H : AdjMatrix (k + 2)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k)
  if pattern (sample H root) then
    sampleCut ((n - k : ℕ) : ℤ) (2 * threshold)
      (doubledExpectedWeight (hostColor rootColor profileColor H) (adjWeight H 1))
      root (Fin.natAdd k 0) (Fin.natAdd k 1)
  else 0

theorem sum_conditionedExpectedCut_nonneg {n k : ℕ} {A : AdjMatrix n}
    (hSymm : Symmetric A) (hLoopless : Loopless A)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern] (rootColor : Fin k → Bool)
    (profileColor : (Fin k → Bool) → Option Bool) (threshold : ℤ)
    (hle : ∀ c : Fin n → Bool, threshold ≤ ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
      conditionedExpectedCut n pattern rootColor profileColor threshold (sample A e) := by
  classical
  let selectRoot (root : Fin k ↪ Fin n) := pattern (sample A root)
  let _ : DecidablePred selectRoot := fun root => inferInstanceAs (Decidable (pattern (sample A root)))
  have h := sum_sampleExpectedCut_nonneg selectRoot threshold (graphColor rootColor profileColor A)
    (adjWeight A 1) (adjWeight_symm hSymm 1) (adjWeight_diag hLoopless 1) hle
  convert h using 1
  apply sum_congr rfl
  intro e _
  simp only [conditionedExpectedCut, selectRoot, sample_sample, sampleCut, doubledExpectedWeight,
    host_to_graph_color rootColor profileColor A, adjWeight, sample,
    Function.Embedding.trans_apply, Fintype.card_fin]
  by_cases hp : pattern (sample A ((Fin.castAddEmb 2).trans e)) <;> simp only [hp, if_true, if_false]
  congr

/-- Evaluate an integer flag weight on the root incidence and the outer graph. -/
def flagWeight {n k r : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n) (outer : Fin r ↪ Fin n)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) : ℤ :=
  flagScore (fun i => rootProfile A root (outer i)) (sample A outer)

/-- Host-local Gram row using arbitrary fixed positions for each overlap. -/
def conditionedMoment {k r h : ℕ} (n : ℕ) (pattern : AdjMatrix k → Prop)
    [DecidablePred pattern] [Fintype (Overlap (Fin r) (Fin r))]
    [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) (H : AdjMatrix (k + h)) : ℤ :=
  let root := Fin.castAddEmb h (n := k)
  let outer := Fin.natAddEmb k (m := h)
  if pattern (sample H root) then
    ∑ p : Overlap (Fin r) (Fin r),
      ((n - k).descFactorial (Fintype.card (Fin r ⊕ Fresh p)) : ℤ) *
        overlapProduct (fun sub => flagWeight H root sub flagScore) p (positions p) outer
  else 0

private theorem split_outer_embedding {n k h : ℕ} (e : Fin (k + h) ↪ Fin n) :
    ((splitSample k h (Fin n) e).2).trans (Function.Embedding.subtype _) =
      (Fin.natAddEmb k).trans e := by
  apply Function.Embedding.ext
  intro i
  exact splitSample_snd_val e i

theorem sum_conditionedMoment_nonneg {n k r h : ℕ} (A : AdjMatrix n)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    0 ≤ ∑ e : Fin (k + h) ↪ Fin n,
      conditionedMoment n pattern positions flagScore (sample A e) := by
  classical
  let selectRoot (root : Fin k ↪ Fin n) := pattern (sample A root)
  let _ : DecidablePred selectRoot := fun root => inferInstanceAs (Decidable (pattern (sample A root)))
  let score (root : Fin k ↪ Fin n) (outer : Fin r ↪ ↥(Set.range root)ᶜ) : ℤ :=
    flagWeight A root (outer.trans (Function.Embedding.subtype _)) flagScore
  have hle := sum_sampleMoment_nonneg positions selectRoot score
  convert hle using 1
  apply sum_congr rfl
  intro e _
  simp only [conditionedMoment, selectRoot, sample_sample, overlapProduct, score, flagWeight,
    rootProfile_sample, Function.Embedding.trans_assoc, split_outer_embedding, Fintype.card_fin]
  simp only [splitSample_fst, Function.Embedding.trans_apply]

/-- The conditional cut inequality also holds for any specified family of roots. -/
theorem sum_conditionedExpectedCut_selected_nonneg {n k : ℕ} {A : AdjMatrix n}
    (hSymm : Symmetric A) (hLoopless : Loopless A) (keep : (Fin k ↪ Fin n) → Prop)
    [DecidablePred keep] (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (rootColor : Fin k → Bool) (profileColor : (Fin k → Bool) → Option Bool) (threshold : ℤ)
    (hle : ∀ c : Fin n → Bool, threshold ≤ ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n, if keep ((Fin.castAddEmb 2).trans e) then
      conditionedExpectedCut n pattern rootColor profileColor threshold (sample A e) else 0 := by
  classical
  let select (root : Fin k ↪ Fin n) := keep root ∧ pattern (sample A root)
  let _ : DecidablePred select := fun root => inferInstanceAs (Decidable (keep root ∧ pattern (sample A root)))
  have h := sum_sampleExpectedCut_nonneg select threshold (graphColor rootColor profileColor A)
    (adjWeight A 1) (adjWeight_symm hSymm 1) (adjWeight_diag hLoopless 1) hle
  convert h using 1
  apply sum_congr rfl
  intro e _
  have hc := host_to_graph_color rootColor profileColor A e
  simp only [conditionedExpectedCut, select, sample_sample, sampleCut, doubledExpectedWeight,
    hc, adjWeight, sample, Function.Embedding.trans_apply, Fintype.card_fin]
  by_cases hk : keep ((Fin.castAddEmb 2).trans e) <;>
    by_cases hp : pattern (sample A ((Fin.castAddEmb 2).trans e)) <;>
    simp only [hk, hp, if_true, if_false, and_true, and_false]
  congr

/-- The conditional Gram inequality can likewise select any specified family of roots. -/
theorem sum_conditionedMoment_selected_nonneg {n k r h : ℕ} (A : AdjMatrix n)
    (keep : (Fin k ↪ Fin n) → Prop) [DecidablePred keep]
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    0 ≤ ∑ e : Fin (k + h) ↪ Fin n, if keep ((Fin.castAddEmb h).trans e) then
      conditionedMoment n pattern positions flagScore (sample A e) else 0 := by
  classical
  let select (root : Fin k ↪ Fin n) := keep root ∧ pattern (sample A root)
  let _ : DecidablePred select := fun root => inferInstanceAs (Decidable (keep root ∧ pattern (sample A root)))
  let score (root : Fin k ↪ Fin n) (outer : Fin r ↪ ↥(Set.range root)ᶜ) : ℤ :=
    flagWeight A root (outer.trans (Function.Embedding.subtype _)) flagScore
  have hle := sum_sampleMoment_nonneg positions select score
  convert hle using 1
  apply sum_congr rfl
  intro e _
  simp only [conditionedMoment, select, sample_sample, overlapProduct, score, flagWeight,
    rootProfile_sample, Function.Embedding.trans_assoc, split_outer_embedding, Fintype.card_fin]
  simp only [splitSample_fst, Function.Embedding.trans_apply]
  by_cases hk : keep ((Fin.castAddEmb h).trans e) <;>
    by_cases hp : pattern (sample A ((Fin.castAddEmb h).trans e)) <;>
    simp only [hk, hp, if_true, if_false, and_true, and_false]

end Erdos23Enumeration
