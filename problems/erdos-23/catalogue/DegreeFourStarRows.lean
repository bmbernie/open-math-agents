import DegreeFourStarReplay
import PinnedProfileInequalities
import PinnedWeightedRows
import MatchingNeighborhoodCut
import BiasSquaredCut

/-! The certificate row types used for samples containing a degree-four star. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset
open PinnedWeightedRows (Label graphWeight)

def ofWeighted {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (threshold : ℤ) (coeff : Label (k + 1) → Label (k + 1) → ℤ)
    (coeffSymmetric : ∀ a b, coeff a b = coeff b a)
    (graph : ∀ A v, context A v → Symmetric A ∧ Loopless A)
    (valid : ∀ A v, context A v → ∀ root : Fin (k + 1) ↪ Fin n,
      root 0 = v → rootMatches word (sample A root) →
      threshold ≤ ∑ x, ∑ y, graphWeight coeff A root x y) : SupportedRow n h context where
  order := k + 2
  fits := fit
  raw := PinnedWeightedRows.raw n word threshold coeff
  supported := supported_of_pattern (r := 2) hd _ (by
    intro B hm
    simp [PinnedWeightedRows.raw, hm])
  nonnegative A v facts :=
    PinnedWeightedRows.sum_raw_nonnegative v (graph A v facts).1 (graph A v facts).2
      word threshold coeff coeffSymmetric (valid A v facts)

def ofLocal {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ n)
    (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4) (C : ℤ)
    (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (valid : ∀ A v, context A v → ∀ root : Fin (k + 1) ↪ Fin n,
      root 0 = v → rootMatches word (sample A root) →
      0 ≤ PinnedLocalSampling.ambient A root C L P) : SupportedRow n h context where
  order := k + 2
  fits := fit
  raw := PinnedLocalSampling.raw n word C L P
  supported := supported_of_pattern (r := 2) hd _ (by
    intro B hm
    simp [PinnedLocalSampling.raw, hm])
  nonnegative A v facts :=
    PinnedLocalSampling.nonnegative (by omega) A v word C L P (valid A v facts)

def ofGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h)
    (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4) (table : List (ℕ × ℤ)) :
    SupportedRow n h context where
  order := k + 2
  fits := fit
  raw := conditionedMomentExec (k := k + 1) (r := 1) (h := 2) n (by decide)
    (rootMatches word) (smallFlagWeight table)
  supported := supported_of_pattern (r := 2) hd _ (by
    intro B hm
    simp [conditionedMomentExec, conditionedMoment, hm])
  nonnegative A v _ := by
    let _ := overlapFintype 1
    let _ : ∀ p : Overlap (Fin 1) (Fin 1), Fintype (Fresh p) := freshFintype
    exact sum_conditionedMoment_selected_nonneg A (fun root : Fin (k + 1) ↪ Fin n => root 0 = v)
      (rootMatches word) (overlapPositions (h := 2) (r := 1) (by decide)) (smallFlagWeight table)

def ofGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 4 ≤ h)
    (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4) (table : List (ℕ × ℤ)) :
    SupportedRow n h context where
  order := k + 4
  fits := fit
  raw := conditionedMomentExec (k := k + 1) (r := 2) (h := 4) n (by decide)
    (rootMatches word) (smallFlagWeight table)
  supported := supported_of_pattern (r := 4) hd _ (by
    intro B hm
    simp [conditionedMomentExec, conditionedMoment, hm])
  nonnegative A v _ := by
    let _ := overlapFintype 2
    let _ : ∀ p : Overlap (Fin 2) (Fin 2), Fintype (Fresh p) := freshFintype
    exact sum_conditionedMoment_selected_nonneg A (fun root : Fin (k + 1) ↪ Fin n => root 0 = v)
      (rootMatches word) (overlapPositions (h := 4) (r := 2) (by decide)) (smallFlagWeight table)

def colorCoeff {k : ℕ} (paint : Label k → Option Bool) (a b : Label k) : ℤ :=
  match paint a, paint b with
  | some x, some y => if x = y then 2 else 0
  | _, _ => 1

theorem colorCoeff_symmetric {k : ℕ} (paint : Label k → Option Bool) (a b : Label k) :
    colorCoeff paint a b = colorCoeff paint b a := by
  cases ha : paint a <;> cases hb : paint b <;> simp [colorCoeff, ha, hb, eq_comm]

def colorLabel {k : ℕ} (rootColors rootFree profileColors profileFree : ℕ) : Label k → Option Bool
  | .inl i => if rootFree.testBit i.val then none else some (rootColors.testBit i.val)
  | .inr p => if profileFree.testBit (profileCode p) then none else some (profileColors.testBit (profileCode p))

theorem graphWeight_color {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (paint : Label k → Option Bool) (x y : Fin n) :
    graphWeight (colorCoeff paint) A root x y =
      doubledExpectedWeight (paint ∘ PinnedWeightedRows.graphLabel A root) (adjWeight A 1) x y := by
  by_cases h : A x y = true
  all_goals
    cases hx : paint (PinnedWeightedRows.graphLabel A root x) <;>
    cases hy : paint (PinnedWeightedRows.graphLabel A root y) <;>
    simp [graphWeight, colorCoeff, doubledExpectedWeight, adjWeight, h, hx, hy]

def ofCut {n h lo hi k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) (graph : ∀ A v, context A v → CutObstruction n lo hi A) :
    SupportedRow n h context :=
  ofWeighted fit word hd 104 (colorCoeff paint) (colorCoeff_symmetric paint)
    (fun A v facts => let bad := graph A v facts; ⟨bad.symmetric, bad.loopless⟩)
    (fun A v facts root _ _ => by
      have bad := graph A v facts
      simp_rw [graphWeight_color]
      apply doubledExpectedWeight_bound _ _ _ 52 bad.cutLower
      intro i
      simp [adjWeight, bad.loopless i])

private def simpleGraph (A : AdjMatrix 25) (symmetric : Symmetric A)
    (loopless : Loopless A) : SimpleGraph (Fin 25) where
  Adj x y := A x y = true
  symm := ⟨fun {x y} edge => (symmetric y x).trans edge⟩
  loopless := ⟨fun x edge => Bool.false_ne_true ((loopless x).symm.trans edge)⟩

private theorem simpleGraph_weight (A : AdjMatrix 25) (symmetric : Symmetric A)
    (loopless : Loopless A) (x y : Fin 25) :
    (N5Reduction.w (simpleGraph A symmetric loopless) x y : ℤ) = adjWeight A 1 x y := by
  cases h : A x y <;> simp [N5Reduction.w, simpleGraph, adjWeight, h]

private theorem simpleGraph_cutLower {lo hi : ℕ} {A : AdjMatrix 25}
    (bad : CutObstruction 25 lo hi A) (c : N5Reduction.Col) :
    52 ≤ N5Reduction.loss (simpleGraph A bad.symmetric bad.loopless) c univ := by
  let paint (x : Fin 25) := decide (c x = 1)
  have key (x y : Fin 25) : paint x = paint y ↔ c x = c y := by
    have check : ∀ (a b : Fin 2), decide (a = 1) = decide (b = 1) ↔ a = b := by decide +kernel
    exact check (c x) (c y)
  have le := bad.cutLower paint
  have eq (x y : Fin 25) : (N5Reduction.mono (simpleGraph A bad.symmetric bad.loopless) c x y : ℤ) =
      if paint x = paint y then adjWeight A 1 x y else 0 := by
    by_cases h : c x = c y <;> simp [N5Reduction.mono, key, h, simpleGraph_weight]
  unfold N5Reduction.loss N5Reduction.total
  exact_mod_cast (show (52 : ℤ) ≤ ((∑ x, ∑ y,
    N5Reduction.mono (simpleGraph A bad.symmetric bad.loopless) c x y : ℕ) : ℤ) by
    simpa only [Nat.cast_sum, eq] using le)

open scoped Classical in
private theorem simpleGraph_degree (A : AdjMatrix 25) (hs : Symmetric A) (hl : Loopless A)
    (x : Fin 25) : (simpleGraph A hs hl).degree x = degree A x := by
  rw [← N5Reduction.degreeOn_univ]
  unfold N5Reduction.degreeOn degree
  apply sum_congr rfl
  intro y _
  cases h : A x y <;> simp [N5Reduction.w, simpleGraph, h]

/-- A prescribed edge whose two endpoints are uncolored improves the
independent-coin estimate. -/
def ofMatchingEdge {h lo hi k : ℕ} {context : AdjMatrix 25 → Fin 25 → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) (i j : Fin (k + 1)) (ne : i ≠ j)
    (edge : matrix (k + 1) word i j = true)
    (free_i : paint (.inl i) = none) (free_j : paint (.inl j) = none)
    (graph : ∀ A v, context A v → CutObstruction 25 lo hi A) : SupportedRow 25 h context :=
  ofWeighted fit word hd 106 (colorCoeff paint) (colorCoeff_symmetric paint)
    (fun A v facts => let bad := graph A v facts; ⟨bad.symmetric, bad.loopless⟩) (by
      intro A v facts root _ matched
      let bad := graph A v facts
      let G := simpleGraph A bad.symmetric bad.loopless
      let fixed := paint ∘ PinnedWeightedRows.graphLabel A root
      let pairs := [(root i, root j)]
      have distinct : (pairs.flatMap fun p => [p.1, p.2]).Nodup := by
        simp [pairs, ne]
      have edges (p : Fin 25 × Fin 25) (hp : p ∈ pairs) : G.Adj p.1 p.2 := by
        obtain rfl : p = (root i, root j) := by simpa [pairs] using hp
        exact (matched i j).trans edge
      have free (p : Fin 25 × Fin 25) (hp : p ∈ pairs) : fixed p.1 = none ∧ fixed p.2 = none := by
        obtain rfl : p = (root i, root j) := by simpa [pairs] using hp
        simp [fixed, free_i, free_j]
      have h := expected_cut_matching_lower G 52 (simpleGraph_cutLower bad) fixed pairs distinct edges free
      simp_rw [graphWeight_color]
      norm_num [G, fixed, pairs, simpleGraph_weight] at h
      exact h)

/-- Edges between free vertices yield a credit even when no particular matching
is specified. -/
def freeMassCoeff {k : ℕ} (paint : Label k → Option Bool) (a b : Label k) : ℤ :=
  17 * colorCoeff paint a b - if paint a = none ∧ paint b = none then 1 else 0

def ofFreeMass {h lo hi k : ℕ} {context : AdjMatrix 25 → Fin 25 → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool) (graph : ∀ A v, context A v → CutObstruction 25 lo hi A)
    (cap : ∀ A v, context A v → ∀ x, degree A x ≤ 9) : SupportedRow 25 h context :=
  ofWeighted fit word hd 1768 (freeMassCoeff paint) (by
    intro x y
    by_cases hx : paint x = none <;> by_cases hy : paint y = none <;>
      simp [freeMassCoeff, hx, hy, colorCoeff_symmetric paint x y])
    (fun A v facts => let bad := graph A v facts; ⟨bad.symmetric, bad.loopless⟩) (by
      classical
      intro A v facts root _ _
      let bad := graph A v facts
      let G := simpleGraph A bad.symmetric bad.loopless
      let fixed := paint ∘ PinnedWeightedRows.graphLabel A root
      have maxDegree (x : Fin 25) : G.degree x ≤ 9 :=
        (simpleGraph_degree A bad.symmetric bad.loopless x).trans_le (cap A v facts x)
      have bound := expected_cut_free_mass_lower G maxDegree 52 (simpleGraph_cutLower bad) fixed
      have edge_eq (x y : Fin 25) : graphWeight (freeMassCoeff paint) A root x y =
          17 * doubledExpectedWeight fixed (adjWeight A 1) x y -
            if fixed x = none then if fixed y = none then adjWeight A 1 x y else 0 else 0 := by
        rw [← graphWeight_color A root paint]
        by_cases h : A x y = true
        · by_cases hx : fixed x = none <;> by_cases hy : fixed y = none <;>
            simp_all [fixed, graphWeight, adjWeight, freeMassCoeff]
        · simp [graphWeight, adjWeight, h]
      have mass_eq :
          (N5Reduction.mass G (univ.filter fun x => fixed x = none) : ℤ) =
            ∑ x, ∑ y, if fixed x = none then if fixed y = none then adjWeight A 1 x y else 0 else 0 := by
        unfold N5Reduction.mass N5Reduction.total
        simp only [Nat.cast_sum, sum_filter, ite_sum_zero]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        by_cases hx : fixed x = none <;> by_cases hy : fixed y = none <;>
          simp [hx, hy, G, simpleGraph_weight]
      simp_rw [G, simpleGraph_weight] at bound
      have bound' : (1768 : ℤ) +
          (N5Reduction.mass G (univ.filter fun x => fixed x = none) : ℤ) ≤
          17 * ∑ x, ∑ y, doubledExpectedWeight fixed (adjWeight A 1) x y := by
        norm_num [G] at bound
        exact bound
      rw [mass_eq] at bound'
      simp only [edge_eq, sum_sub_distrib, ← mul_sum]
      linarith)

theorem sum_constantWeight {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n) (s : ℤ) :
    (∑ x, ∑ y, graphWeight (fun _ _ => s) A root x y) = s * (orderedEdges A : ℤ) := by
  simp only [orderedEdges, degree, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : A x y = true <;> simp [graphWeight, h]

def ofDensity {n h lo hi k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (upper : Bool) (graph : ∀ A v, context A v → CutObstruction n lo hi A) : SupportedRow n h context :=
  let s : ℤ := if upper then -1 else 1
  let limit : ℤ := if upper then -(2 * hi) else 2 * lo
  ofWeighted fit word hd limit (fun _ _ => s) (fun _ _ => rfl)
    (fun A v facts => let bad := graph A v facts; ⟨bad.symmetric, bad.loopless⟩) (by
      intro A v facts root _ _
      rw [sum_constantWeight]
      have bad := graph A v facts
      cases upper
      · simpa [s, limit] using (show (2 * (lo : ℤ)) ≤ orderedEdges A by exact_mod_cast bad.edgeLower)
      · have upper := bad.edgeUpper
        simp only [s, limit, if_true, neg_one_mul, neg_le_neg_iff]
        exact_mod_cast upper)

theorem sum_endpointWeight {n k : ℕ} {A : AdjMatrix n} (symm : Symmetric A)
    (root : Fin k ↪ Fin n) (coeff : Label k → ℤ) :
    (∑ x, ∑ y, graphWeight (fun a b => coeff a + coeff b) A root x y) =
      2 * ∑ x, coeff (PinnedWeightedRows.graphLabel A root x) * (degree A x : ℤ) := by
  let B (x y : Fin n) : ℤ := coeff (PinnedWeightedRows.graphLabel A root x) * adjWeight A 1 x y
  have part (x y : Fin n) :
      graphWeight (fun a b => coeff a + coeff b) A root x y = B x y + B y x := by
    simp only [B, graphWeight, adjWeight, symm y x]
    by_cases h : A x y = true <;> simp [h]
  simp_rw [part, sum_add_distrib]
  rw [sum_comm (f := fun x y => B y x), two_mul]
  congr 1
  all_goals
    apply sum_congr rfl
    intro x _
    unfold B degree
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases h : A x y = true <;> simp [adjWeight, h]

def endpointCoeff {k : ℕ} (f : Label k → ℤ) (a b : Label k) : ℤ := f a + f b

def degreeCoeff {k : ℕ} (i : Fin k) (s : ℤ) : Label k → ℤ
  | .inl j => if j = i then s else 0
  | .inr _ => 0

theorem degreeCoeff_graph {n k : ℕ} (A : AdjMatrix n) (root : Fin k ↪ Fin n)
    (i : Fin k) (x : Fin n) (s : ℤ) :
    degreeCoeff i s (PinnedWeightedRows.graphLabel A root x) = if x = root i then s else 0 := by
  cases hl : PinnedWeightedRows.graphLabel A root x with
  | inl j =>
    have hx := (PinnedWeightedRows.graphLabel_eq_inl A root x j).1 hl
    rw [hx]
    simp [degreeCoeff, root.injective.eq_iff]
  | inr p =>
    have hx : x ≠ root i := by
      intro eq
      have bad := (PinnedWeightedRows.graphLabel_eq_inl A root x i).2 eq
      rw [hl] at bad
      contradiction
    simp [degreeCoeff, hx]

def ofRootDegree {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (i : Fin (k + 1)) (sign limit : ℤ)
    (graph : ∀ A v, context A v → Symmetric A ∧ Loopless A)
    (valid : ∀ A v, context A v → ∀ x, limit ≤ sign * (degree A x : ℤ)) :
    SupportedRow n h context :=
  ofWeighted fit word hd (2 * limit) (endpointCoeff (degreeCoeff i sign))
    (fun a b => add_comm _ _) graph (by
      intro A v facts root _ _
      unfold endpointCoeff
      rw [sum_endpointWeight (graph A v facts).1]
      have eq (x : Fin n) : degreeCoeff i sign (PinnedWeightedRows.graphLabel A root x) *
          (degree A x : ℤ) = if root i = x then sign * (degree A x : ℤ) else 0 := by
        rw [degreeCoeff_graph]
        by_cases hx : x = root i <;> simp [hx, eq_comm]
      simp_rw [eq]
      rw [sum_ite_eq, if_pos (mem_univ _)]
      gcongr
      exact valid A v facts (root i))

def starCoeff {k : ℕ} (word : ℕ) (sign : ℤ) : Label (k + 1) → ℤ
  | .inl j => if matrix (k + 1) word 0 j = true then sign else 0
  | .inr _ => 0

theorem starCoeff_graph {n k word : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (matched : rootMatches word (sample A root))
    (hd : degree (matrix (k + 1) word) 0 = degree A (root 0))
    (x : Fin n) (s : ℤ) : starCoeff (k := k) word s (PinnedWeightedRows.graphLabel A root x) =
      if A (root 0) x = true then s else 0 := by
  cases hl : PinnedWeightedRows.graphLabel A root x with
  | inl j =>
    have hx := (PinnedWeightedRows.graphLabel_eq_inl A root x j).1 hl
    have ad : A (root 0) (root j) = matrix (k + 1) word 0 j := matched 0 j
    simp only [starCoeff, hx, ad]
  | inr p =>
    have hx : A (root 0) x = false := Bool.eq_false_iff.mpr (by
      intro edge
      have he : sample A root = matrix (k + 1) word := funext fun i => funext (matched i)
      obtain ⟨j, rfl⟩ := neighbor_in_full_sample A root 0 (he.symm ▸ hd) edge
      rw [PinnedWeightedRows.graphLabel_root] at hl
      contradiction)
    simp [starCoeff, hx]

def ofCross {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (sign limit : ℤ)
    (graph : ∀ A v, context A v → Symmetric A ∧ Loopless A ∧ degree A v = 4)
    (valid : ∀ A v, context A v → limit ≤ sign * (starDegreeMass A v : ℤ)) :
    SupportedRow n h context :=
  ofWeighted fit word hd (2 * limit) (endpointCoeff (starCoeff word sign)) (fun a b => add_comm _ _)
    (fun A v facts => ⟨(graph A v facts).1, (graph A v facts).2.1⟩) (by
      intro A v facts root hroot matched
      unfold endpointCoeff
      rw [sum_endpointWeight (graph A v facts).1]
      have de : degree A (root 0) = 4 := by rw [hroot, (graph A v facts).2.2]
      have eq (x : Fin n) : starCoeff word sign (PinnedWeightedRows.graphLabel A root x) *
          (degree A x : ℤ) = if A (root 0) x = true then sign * (degree A x : ℤ) else 0 := by
        rw [starCoeff_graph A root matched (hd.trans de.symm)]
        split <;> simp_all
      simp_rw [eq]
      rw [← sum_filter, ← mul_sum, ← Nat.cast_sum, hroot]
      exact mul_le_mul_of_nonneg_left (valid A v facts) (by decide))

def ofOuterDegree {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ n) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (target : Fin (k + 1) → Bool) (limit : ℕ) (sign : ℤ)
    (graph : ∀ A v, context A v → Symmetric A ∧ Loopless A)
    (valid : ∀ A v, context A v → ∀ x, 0 ≤ sign * ((degree A x : ℤ) - limit)) :
    SupportedRow n h context :=
  ofLocal fit room word hd 0
    (fun p => if p = target then sign * ((PinnedLocalSampling.profileSize target : ℤ) - limit) else 0)
    (fun p _ edge => if p = target ∧ edge = true then sign else 0) (by
      intro A v facts root _ _
      exact PinnedLocalSampling.ambient_outside_degree (graph A v facts).1 (graph A v facts).2
        root target limit sign (valid A v facts))

def ofOuterSaturation {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ n) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4) (i : Fin (k + 1))
    (target : Fin (k + 1) → Bool) (absent : target i = false)
    (noCommon : ∀ j, target j = true → matrix (k + 1) word i j = false)
    (graph : ∀ A v, context A v → Symmetric A ∧ Loopless A)
    (valid : ∀ A v, context A v → ∀ x y, x ≠ y → A x y = false →
      ∃ z, A x z = true ∧ A y z = true) : SupportedRow n h context :=
  ofLocal fit room word hd 0 (fun p => if p = target then -1 else 0)
    (fun p q edge => if p = target ∧ q i = true ∧ edge = true then 1 else 0) (by
      intro A v facts root _ matched
      exact PinnedLocalSampling.ambient_outside_saturation (graph A v facts).1 (graph A v facts).2
        (valid A v facts) root i target absent (fun j hj => (matched i j).trans (noCommon j hj)))

private theorem sum_root_outside {n k : ℕ} (root : Fin k ↪ Fin n) (f : Fin n → ℤ) :
    (∑ i, f (root i)) + (∑ x : ↥(Set.range root)ᶜ, f x.1) = ∑ x, f x := by
  classical
  let R := (univ : Finset (Fin k)).map root
  let align : ↥(Set.range root)ᶜ ≃ ↥(Rᶜ) := Equiv.subtypeEquivProp (by ext v; simp [R])
  have outside : (∑ x : ↥(Set.range root)ᶜ, f x.1) = ∑ x : ↥(Rᶜ), f x.1 :=
    align.sum_comp (fun x => f x.1)
  have inside : (∑ x ∈ R, f x) = ∑ i, f (root i) := sum_map (univ : Finset (Fin k)) root f
  rw [outside, sum_coe_sort, ← inside, ← sum_union disjoint_compl_right, union_compl]

def rootShapeValue {k : ℕ} (P : AdjMatrix (k + 1)) (size : ℕ) (sign : ℤ) : ℤ :=
  ∑ j : Fin (k + 1), if j ≠ 0 ∧ P 0 j = false ∧ starProfileSize P 0 j = size then sign else 0

def outsideShapeValue {k : ℕ} (P : AdjMatrix (k + 1)) (size : ℕ) (sign : ℤ)
    (profile : Fin (k + 1) → Bool) : ℤ :=
  if profile 0 = false ∧ starLabelCount P 0 profile = size then sign else 0

theorem ambient_shape_eq {n k : ℕ} {A : AdjMatrix n} (hs : Symmetric A)
    (root : Fin (k + 1) ↪ Fin n) (P : AdjMatrix (k + 1)) (matched : sample A root = P)
    (degree_eq : degree P 0 = degree A (root 0)) (size : ℕ) (sign : ℤ) :
    rootShapeValue P size sign +
        (∑ x : ↥(Set.range root)ᶜ, outsideShapeValue P size sign (rootProfile A root x.1)) =
      sign * (starProfileCount A (root 0) size : ℤ) := by
  classical
  let f (x : Fin n) : ℤ :=
    if x ≠ root 0 ∧ A (root 0) x = false ∧ starProfileSize A (root 0) x = size then sign else 0
  rw [← matched] at degree_eq ⊢
  have hr (x : ↥(Set.range root)ᶜ) : outsideShapeValue (sample A root) size sign
      (rootProfile A root x.1) = f x.1 := by
    have distinct : x.1 ≠ root 0 := fun eq => x.2 ⟨0, eq.symm⟩
    simp [outsideShapeValue, starLabelCount_eq A hs root 0 x.1 degree_eq, rootProfile, f, distinct]
  have hi (j : Fin (k + 1)) :
      (if j ≠ 0 ∧ sample A root 0 j = false ∧ starProfileSize (sample A root) 0 j = size
        then sign else 0) = f (root j) := by
    simp [f, root.injective.eq_iff, sample, starProfileSize_sample A root 0 j degree_eq]
  simp only [rootShapeValue, hi, hr]
  rw [sum_root_outside, sum_starProfileCount, mul_sum]
  apply sum_congr rfl
  intro x _
  unfold f
  split <;> simp_all

def ofShape {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ n)
    (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (size : ℕ) (sign limit : ℤ)
    (graph : ∀ A v, context A v → Symmetric A ∧ degree A v = 4)
    (valid : ∀ A v, context A v → limit ≤ sign * (starProfileCount A v size : ℤ)) :
    SupportedRow n h context :=
  ofLocal fit room word hd (rootShapeValue (matrix (k + 1) word) size sign - limit)
    (outsideShapeValue (matrix (k + 1) word) size sign) (fun _ _ _ => 0) (by
      intro A v facts root hroot matched
      have hm : sample A root = matrix (k + 1) word := funext fun i => funext (matched i)
      have hd' : degree (matrix (k + 1) word) 0 = degree A (root 0) := by
        rw [hd, hroot, (graph A v facts).2]
      have eq := ambient_shape_eq (graph A v facts).1 root _ hm hd' size sign
      rw [hroot] at eq
      unfold PinnedLocalSampling.ambient
      simp only [sum_const_zero, add_zero]
      linarith [valid A v facts])

private theorem sum_outside {n k : ℕ} (root : Fin k ↪ Fin n) (f : Fin n → ℤ) :
    (∑ x : ↥(Set.range root)ᶜ, f x.1) = ∑ x ∈ (univ.map root)ᶜ, f x := by
  classical
  let align : ↥(Set.range root)ᶜ ≃ ↥((univ.map root)ᶜ) :=
    Equiv.subtypeEquivProp (by ext v; simp)
  exact (align.sum_comp (fun x => f x.1)).trans (sum_coe_sort _ _)

def weightBase {k : ℕ} (P : AdjMatrix k) (coeff : Label k → Label k → ℤ) : ℤ :=
  ∑ i, ∑ j, if P i j then coeff (.inl i) (.inl j) else 0

def weightLinear {k : ℕ} (coeff : Label k → Label k → ℤ) (p : Fin k → Bool) : ℤ :=
  2 * ∑ i, if p i then coeff (.inl i) (.inr p) else 0

def weightPair {k : ℕ} (coeff : Label k → Label k → ℤ) (p q : Fin k → Bool) (edge : Bool) : ℤ :=
  if edge then coeff (.inr p) (.inr q) else 0

theorem ambient_weight_eq {n k : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (hl : Loopless A) (root : Fin (k + 1) ↪ Fin n) (P : AdjMatrix (k + 1))
    (matched : Matches A P root) (threshold : ℤ)
    (coeff : Label (k + 1) → Label (k + 1) → ℤ) (symm : ∀ a b, coeff a b = coeff b a) :
    PinnedLocalSampling.ambient A root (weightBase P coeff - threshold)
      (weightLinear coeff) (weightPair coeff) =
      (∑ x, ∑ y, graphWeight coeff A root x y) - threshold := by
  classical
  let R := (univ : Finset (Fin (k + 1))).map root
  let w := graphWeight coeff A root
  have wSymm (x y : Fin n) : w x y = w y x := by
    simp only [w, graphWeight]
    rw [hs y x, symm (PinnedWeightedRows.graphLabel A root y) (PinnedWeightedRows.graphLabel A root x)]
  have intra : weightBase P coeff = ∑ x ∈ R, ∑ y ∈ R, w x y := by
    unfold weightBase R
    simp only [w, sum_map, graphWeight, PinnedWeightedRows.graphLabel_root]
    simp_rw [show ∀ i j, A (root i) (root j) = P i j from matched]
  have cross (x : ↥(Set.range root)ᶜ) : weightLinear coeff (rootProfile A root x.1) =
      2 * ∑ y ∈ R, w y x.1 := by
    simp only [weightLinear, R, sum_map, w, graphWeight, rootProfile,
      PinnedWeightedRows.graphLabel_root, PinnedWeightedRows.graphLabel_outside]
    rfl
  have outer (x y : ↥(Set.range root)ᶜ) :
      (if x ≠ y then weightPair coeff (rootProfile A root x.1) (rootProfile A root y.1) (A x.1 y.1)
        else 0) = w x.1 y.1 := by
    by_cases h : x = y
    · subst y
      simp [w, graphWeight, hl x.1]
    · rw [if_pos h]
      simp only [w, weightPair, graphWeight, PinnedWeightedRows.graphLabel_outside]
  have split := sum_split R w wSymm
  let two (x y : ↥(Set.range root)ᶜ) :=
    weightPair coeff (rootProfile A root x.1) (rootProfile A root y.1) (A x.1 y.1)
  have pair_conv : (∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, two (e 0) (e 1)) =
      ∑ x : ↥(Set.range root)ᶜ, ∑ y : ↥(Set.range root)ᶜ, w x.1 y.1 := by
    rw [PinnedLocalSampling.sum_distinct two]
    simp only [two, outer]
  unfold PinnedLocalSampling.ambient
  change weightBase P coeff - threshold + (∑ x : ↥(Set.range root)ᶜ,
    weightLinear coeff (rootProfile A root x.1)) + (∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ,
      two (e 0) (e 1)) = _
  rw [intra, pair_conv]
  simp only [cross, ← mul_sum]
  have edgeOutside : (∑ x : ↥(Set.range root)ᶜ, ∑ y : ↥(Set.range root)ᶜ, w x.1 y.1) =
      ∑ x ∈ Rᶜ, ∑ y ∈ Rᶜ, w x y := by
    simp_rw [sum_outside root (w _)]
    exact sum_outside root (fun x => ∑ y ∈ Rᶜ, w x y)
  rw [edgeOutside, sum_outside root (fun x => ∑ y ∈ R, w y x)]
  linarith

private theorem ambient_sub {n k : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (C D : ℤ) (L M : (Fin (k + 1) → Bool) → ℤ)
    (P Q : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ) (s t : ℤ) :
    PinnedLocalSampling.ambient A root (s * C - t * D) (fun p => s * L p - t * M p)
        (fun p q edge => s * P p q edge - t * Q p q edge) =
      s * PinnedLocalSampling.ambient A root C L P - t * PinnedLocalSampling.ambient A root D M Q := by
  unfold PinnedLocalSampling.ambient
  simp only [sum_sub_distrib, ← mul_sum]
  ring

private theorem ambient_sum {n k : ℕ} {I : Type*} [Fintype I] (A : AdjMatrix n)
    (root : Fin (k + 1) ↪ Fin n) (C : I → ℤ) (L : I → (Fin (k + 1) → Bool) → ℤ)
    (P : I → (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ) :
    PinnedLocalSampling.ambient A root (∑ i, C i) (fun p => ∑ i, L i p)
        (fun p q edge => ∑ i, P i p q edge) =
      ∑ i, PinnedLocalSampling.ambient A root (C i) (L i) (P i) := by
  unfold PinnedLocalSampling.ambient
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun (x : ↥(Set.range root)ᶜ) (i : I) => L i (rootProfile A root x.1)),
    sum_comm (f := fun (e : Fin 2 ↪ ↥(Set.range root)ᶜ) (i : I) =>
      P i (rootProfile A root (e 0).1) (rootProfile A root (e 1).1) (A (e 0).1 (e 1).1))]

def biasRoot {k : ℕ} (P : AdjMatrix k) (paint : Label k → Option Bool) (i : Fin k) : ℤ :=
  ∑ j, if P i j then cutSign (paint (.inl j)) else 0

def biasProfile {k : ℕ} (paint : Label k → Option Bool) (i : Fin k) (p : Fin k → Bool) : ℤ :=
  if p i then cutSign (paint (.inr p)) else 0

def biasBase {k : ℕ} (P : AdjMatrix k) (paint : Label k → Option Bool) : ℤ :=
  ∑ i, if paint (.inl i) = none then (biasRoot P paint i)^2 else 0

def biasLinear {k : ℕ} (P : AdjMatrix k) (paint : Label k → Option Bool) (p : Fin k → Bool) : ℤ :=
  ∑ i, if paint (.inl i) = none then
    2 * biasRoot P paint i * biasProfile paint i p + (biasProfile paint i p)^2 else 0

def biasPair {k : ℕ} (paint : Label k → Option Bool) (p q : Fin k → Bool) : ℤ :=
  ∑ i, if paint (.inl i) = none then biasProfile paint i p * biasProfile paint i q else 0

theorem ambient_bias_eq {k : ℕ} {A : AdjMatrix 25}
    (bad : CutObstruction 25 lo hi A) (root : Fin (k + 1) ↪ Fin 25) (P : AdjMatrix (k + 1))
    (matched : Matches A P root) (paint : Label (k + 1) → Option Bool)
    (fixedOutside : ∀ p, (paint (.inr p)).isSome = true) :
    PinnedLocalSampling.ambient A root (biasBase P paint) (biasLinear P paint)
        (fun p q _ => biasPair paint p q) =
      ∑ x, if (paint ∘ PinnedWeightedRows.graphLabel A root) x = none then
        (neighborBias (simpleGraph A bad.symmetric bad.loopless)
          (paint ∘ PinnedWeightedRows.graphLabel A root) x)^2 else 0 := by
  classical
  let G := simpleGraph A bad.symmetric bad.loopless
  let fixed := paint ∘ PinnedWeightedRows.graphLabel A root
  let bias := neighborBias G fixed
  have combine (i : Fin (k + 1)) :
      biasRoot P paint i + (∑ x : ↥(Set.range root)ᶜ, biasProfile paint i (rootProfile A root x.1)) =
        bias (root i) := by
    let f (y : Fin 25) : ℤ := cutSign (fixed y) * adjWeight A 1 (root i) y
    have before : (∑ j, f (root j)) = biasRoot P paint i := by
      apply sum_congr rfl
      intro j _
      simp only [f, fixed, Function.comp_apply, PinnedWeightedRows.graphLabel_root, adjWeight]
      rw [matched i j]
      cases P i j <;> simp
    have after (x : ↥(Set.range root)ᶜ) : f x.1 = biasProfile paint i (rootProfile A root x.1) := by
      simp only [f, fixed, Function.comp_apply, PinnedWeightedRows.graphLabel_outside, biasProfile,
        rootProfile, adjWeight]
      by_cases e : A (root i) x.1 = true <;> simp [e]
    rw [← before, show (∑ x : ↥(Set.range root)ᶜ, biasProfile paint i (rootProfile A root x.1)) =
        ∑ x : ↥(Set.range root)ᶜ, f x.1 from sum_congr rfl (fun x _ => (after x).symm),
      sum_root_outside]
    simp [bias, neighborBias, G, f, simpleGraph_weight]
  have term (i : Fin (k + 1)) :
      PinnedLocalSampling.ambient A root
        (if paint (.inl i) = none then (biasRoot P paint i)^2 else 0)
        (fun p => if paint (.inl i) = none then
          2 * biasRoot P paint i * biasProfile paint i p + (biasProfile paint i p)^2 else 0)
        (fun p q _ => if paint (.inl i) = none then biasProfile paint i p * biasProfile paint i q else 0) =
      if fixed (root i) = none then (bias (root i)) ^ 2 else 0 := by
    by_cases hi : paint (.inl i) = none
    · simp only [hi, if_true, fixed, Function.comp_apply, PinnedWeightedRows.graphLabel_root]
      rw [← combine i]
      have square := PinnedLocalSampling.ambient_product A root (biasRoot P paint i) (biasRoot P paint i)
        (biasProfile paint i) (biasProfile paint i)
      simp only [pow_two]
      rw [← square]
      congr 1
      funext p
      ring
    · simp [hi, fixed, PinnedLocalSampling.ambient]
  let f (x : Fin 25) : ℤ := if fixed x = none then (bias x)^2 else 0
  have zero (x : ↥(Set.range root)ᶜ) : f x.1 = 0 := by
    have hs := fixedOutside (rootProfile A root x.1)
    have h : paint (.inr (rootProfile A root x.1)) ≠ none := fun e => by simp [e] at hs
    simp [f, fixed, h]
  let C (i : Fin (k + 1)) := if paint (.inl i) = none then (biasRoot P paint i)^2 else 0
  let L (i : Fin (k + 1)) (p : Fin (k + 1) → Bool) :=
    if paint (.inl i) = none then 2 * biasRoot P paint i * biasProfile paint i p + (biasProfile paint i p)^2 else 0
  let Q (i : Fin (k + 1)) (p q : Fin (k + 1) → Bool) (_ : Bool) :=
    if paint (.inl i) = none then biasProfile paint i p * biasProfile paint i q else 0
  change PinnedLocalSampling.ambient A root (∑ i, C i) (fun p => ∑ i, L i p)
    (fun p q edge => ∑ i, Q i p q edge) = _
  rw [ambient_sum A root C L Q]
  simp_rw [show ∀ i, PinnedLocalSampling.ambient A root (C i) (L i) (Q i) = f (root i) from term]
  change (∑ i, f (root i)) = ∑ x, f x
  rw [← sum_root_outside root f, sum_eq_zero (fun x _ => zero x), add_zero]

def ofRootBias {h k lo hi : ℕ} {context : AdjMatrix 25 → Fin 25 → Prop}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ 25) (word : ℕ)
    (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : Label (k + 1) → Option Bool)
    (fixedOutside : ∀ p, (paint (.inr p)).isSome = true)
    (independent : ∀ i j, paint (.inl i) = none → paint (.inl j) = none →
      matrix (k + 1) word i j = false)
    (graph : ∀ A v, context A v → CutObstruction 25 lo hi A)
    (cap : ∀ A v, context A v → ∀ x, degree A x ≤ 9) : SupportedRow 25 h context :=
  let P := matrix (k + 1) word
  let c := colorCoeff paint
  ofLocal fit room word hd (9 * (weightBase P c - 104) - 2 * biasBase P paint)
    (fun p => 9 * weightLinear c p - 2 * biasLinear P paint p)
    (fun p q edge => 9 * weightPair c p q edge - 2 * biasPair paint p q) (by
      classical
      intro A v facts root _ matched
      let bad := graph A v facts
      let G := simpleGraph A bad.symmetric bad.loopless
      let fixed := paint ∘ PinnedWeightedRows.graphLabel A root
      have maxDegree (x : Fin 25) : G.degree x ≤ 9 :=
        (simpleGraph_degree A bad.symmetric bad.loopless x).trans_le (cap A v facts x)
      have freeRoot (x : Fin 25) (hx : fixed x = none) :
          ∃ i, root i = x ∧ paint (.inl i) = none := by
        cases he : PinnedWeightedRows.graphLabel A root x with
        | inl i =>
          have same := (PinnedWeightedRows.graphLabel_eq_inl A root x i).1 he
          exact ⟨i, same.symm, by simpa [fixed, he] using hx⟩
        | inr p =>
          have hc : paint (.inr p) = none := by simpa [fixed, he] using hx
          have h := fixedOutside p
          simp [hc] at h
      have freeIndependent (x y : Fin 25) (hx : fixed x = none) (hy : fixed y = none) : ¬ G.Adj x y := by
        obtain ⟨i, rfl, hi⟩ := freeRoot x hx
        obtain ⟨j, rfl, hj⟩ := freeRoot y hy
        have he : A (root i) (root j) = false := (matched i j).trans (independent i j hi hj)
        simp [G, simpleGraph, he]
      have bound := expected_cut_biasSquared_lower G maxDegree 52 (simpleGraph_cutLower bad) fixed freeIndependent
      rw [ambient_sub, ambient_weight_eq bad.symmetric bad.loopless root P matched 104 c
        (colorCoeff_symmetric paint), ambient_bias_eq bad root P matched paint fixedOutside]
      simp only [c, graphWeight_color]
      norm_num [G, simpleGraph_weight] at bound
      change _ ≤ _ at bound
      linarith)

end Erdos23Catalogue.DegreeFourStarCoverage
