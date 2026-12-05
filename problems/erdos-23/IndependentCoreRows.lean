import IndependentCut
import Mathlib.Tactic.Ring

/-! Constraints on the neighborhoods of an independent set in its complementary core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

noncomputable def coreProfile (G : SimpleGraph V) (T : Finset V) (x : V) : Finset V :=
  T.filter (G.Adj x)

theorem coreProfile_independent (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (T : Finset V) (x : V) : ∀ y ∈ coreProfile G T x, ∀ z ∈ coreProfile G T x, ¬ G.Adj y z := by
  intro y hy z hz hyz
  exact ht {x, y, z} (is3Clique_triple_iff.mpr
    ⟨(mem_filter.mp hy).2, (mem_filter.mp hz).2, hyz⟩)

private theorem card_coreProfile (G : SimpleGraph V) (T : Finset V) (x : V) :
    (coreProfile G T x).card = ∑ y ∈ T, w G x y := by
  rw [coreProfile, card_filter]
  rfl

theorem card_coreProfile_compl (G : SimpleGraph V) (S : Finset V)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) {x : V} (hx : x ∈ S) :
    (coreProfile G Sᶜ x).card = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [coreProfile, mem_filter, mem_compl, mem_neighborFinset]
  exact ⟨And.right, fun hadj => ⟨fun hy => independent x hx y hy hadj, hadj⟩⟩

theorem coreProfile_capacity (G : SimpleGraph V) (S : Finset V) {y : V} (hy : y ∈ Sᶜ) :
    (∑ x ∈ S, if y ∈ coreProfile G Sᶜ x then (1 : ℕ) else 0) + (∑ z ∈ Sᶜ, w G y z) =
      G.degree y := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  change _ = ∑ z, w G y z
  rw [← sum_add_sum_compl S (w G y)]
  apply congrArg (fun t => t + ∑ z ∈ Sᶜ, w G y z)
  exact sum_congr rfl fun x _ => by simp [coreProfile, hy, w, G.adj_comm x y]

theorem coreProfile_edge_count (G : SimpleGraph V) (S : Finset V)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    2 * (∑ x ∈ S, (coreProfile G Sᶜ x).card) + total (w G) Sᶜ = 2 * G.edgeFinset.card := by
  have deg (i : V) : G.degree i = ∑ j, w G i j := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    rfl
  have zero : total (w G) S = 0 := by
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [w, independent i hi j hj]
  have transpose : (∑ i ∈ Sᶜ, ∑ j ∈ S, w G i j) = ∑ j ∈ S, ∑ i ∈ Sᶜ, w G j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by simp only [w, G.adj_comm i j]
  have count := G.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl S (fun i => G.degree i)] at count
  simp_rw [deg, ← sum_add_sum_compl S (w G _), sum_add_distrib] at count
  rw [transpose] at count
  change total (w G) S + _ + (_ + total (w G) Sᶜ) = _ at count
  rw [zero, zero_add] at count
  simp only [card_coreProfile]
  omega

theorem coreProfile_loss (G : SimpleGraph V) (S : Finset V)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (bad : ∀ c, 52 ≤ loss G c univ) (c : Col) :
    52 ≤ loss G c Sᶜ + 2 * ∑ x ∈ S, min
      (((coreProfile G Sᶜ x).filter (fun y => c y = 0)).card)
      (((coreProfile G Sᶜ x).filter (fun y => c y = 1)).card) := by
  obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S Sᶜ disjoint_compl_right independent c
  have merged : S ∪ Sᶜ = univ := by ext x; simp
  have count (x : V) (b : Fin 2) :
      ((coreProfile G Sᶜ x).filter (fun y => c y = b)).card = colorDegree G Sᶜ c x b := by
    rw [coreProfile, filter_filter, card_filter, colorDegree]
    exact sum_congr rfl fun y _ => by by_cases h : c y = b <;> simp [h, w]
  rw [merged] at hf
  simp_rw [← count] at hf
  exact hf ▸ bad f

inductive CoreProfileRow (T : Finset V) where
  | cut (color : Col)
  | degreeUpper (vertex : T)
  | edgesLower

/-- Scale edge counts by two so every row is an integer expression. -/
noncomputable def CoreProfileRow.value (G : SimpleGraph V) (S : Finset V) (cap lo : ℕ)
    (row : CoreProfileRow Sᶜ) (I : Finset V) : ℤ :=
  match row with
  | .cut color =>
    let penalty := min ((I.filter fun y => color y = 0).card) ((I.filter fun y => color y = 1).card)
    2 * (S.card : ℤ) * penalty - (52 - (loss G color Sᶜ : ℤ))
  | .degreeUpper y =>
    2 * ((cap : ℤ) - (∑ z ∈ Sᶜ, w G y z) - (S.card : ℤ) * (if (y : V) ∈ I then 1 else 0))
  | .edgesLower =>
    2 * (S.card : ℤ) * I.card - (2 * (lo : ℤ) - (total (w G) Sᶜ : ℤ))

theorem CoreProfileRow.sum_value_nonneg (G : SimpleGraph V) (S : Finset V) {cap lo : ℕ}
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (degreeBound : ∀ x, G.degree x ≤ cap)
    (edgeBound : lo ≤ G.edgeFinset.card) (bad : ∀ c, 52 ≤ loss G c univ)
    (row : CoreProfileRow Sᶜ) :
    0 ≤ ∑ x ∈ S, row.value G S cap lo (coreProfile G Sᶜ x) := by
  cases row with
  | cut color =>
    let penalty : ℕ := ∑ x ∈ S, min
      (((coreProfile G Sᶜ x).filter (fun y => color y = 0)).card)
      (((coreProfile G Sᶜ x).filter (fun y => color y = 1)).card)
    have h := coreProfile_loss G S independent bad color
    change 52 ≤ loss G color Sᶜ + 2 * penalty at h
    have hnonneg : (0 : ℤ) ≤ 2 * (penalty : ℤ) -
        (52 - (loss G color Sᶜ : ℤ)) := by omega
    simp only [CoreProfileRow.value, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      ← Nat.cast_sum]
    calc
      (0 : ℤ) ≤ (S.card : ℤ) * (2 * (penalty : ℤ) - (52 - (loss G color Sᶜ : ℤ))) :=
        mul_nonneg (Int.natCast_nonneg S.card) hnonneg
      _ = _ := by dsimp only [penalty]; ring
  | degreeUpper y =>
    have h := coreProfile_capacity G S y.property
    have upper := degreeBound y
    let totalAtVertex : ℕ := ∑ z ∈ Sᶜ, w G y z
    let extent : ℕ := ∑ x ∈ S, if (y : V) ∈ coreProfile G Sᶜ x then 1 else 0
    change extent + totalAtVertex = G.degree y at h
    simp only [CoreProfileRow.value, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have castIndicators : (∑ x ∈ S, if (y : V) ∈ coreProfile G Sᶜ x then (1 : ℤ) else 0) =
        (extent : ℤ) := by
      rw [show (extent : ℤ) = ∑ x ∈ S, ((if (y : V) ∈ coreProfile G Sᶜ x then 1 else 0 : ℕ) : ℤ) from
        Nat.cast_sum _ _]
      apply sum_congr rfl
      intro x _
      split <;> simp
    rw [castIndicators]
    have hnonneg : (0 : ℤ) ≤ (cap : ℤ) - (totalAtVertex : ℤ) - (extent : ℤ) := by omega
    have factored : (0 : ℤ) ≤ 2 * (S.card : ℤ) * ((cap : ℤ) - (totalAtVertex : ℤ) - (extent : ℤ)) :=
      mul_nonneg (mul_nonneg (by decide) (Int.natCast_nonneg S.card)) hnonneg
    calc
      (0 : ℤ) ≤ _ := factored
      _ = _ := by dsimp only [totalAtVertex]; ring
  | edgesLower =>
    let extent : ℕ := ∑ x ∈ S, (coreProfile G Sᶜ x).card
    have h := coreProfile_edge_count G S independent
    change 2 * extent + total (w G) Sᶜ = 2 * G.edgeFinset.card at h
    have hnonneg : (0 : ℤ) ≤ 2 * (extent : ℤ) -
        (2 * (lo : ℤ) - (total (w G) Sᶜ : ℤ)) := by omega
    simp only [CoreProfileRow.value, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
    have factored := mul_nonneg (Int.natCast_nonneg S.card) hnonneg
    calc
      (0 : ℤ) ≤ _ := factored
      _ = _ := by dsimp only [extent]; ring

/-- A nonnegative combination of core rows excludes the independent set when
the combined value is negative on every possible neighborhood in its complement. -/
theorem coreProfileCertificate_eliminates (G : SimpleGraph V) (S : Finset V) {cap lo minDegree : ℕ}
    (ht : G.CliqueFree 3) (nonempty : S.Nonempty)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (degreeBound : ∀ x, G.degree x ≤ cap) (degreeLower : ∀ x ∈ S, minDegree ≤ G.degree x)
    (edgeBound : lo ≤ G.edgeFinset.card) (bad : ∀ c, 52 ≤ loss G c univ)
    (rows : List (ℕ × CoreProfileRow Sᶜ))
    (checked : ∀ I : Finset V, I ⊆ Sᶜ → (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
      minDegree ≤ I.card → I.card ≤ cap →
        (rows.map fun (weight, row) => (weight : ℤ) * row.value G S cap lo I).sum < 0) : False := by
  have negative : (∑ x ∈ S, (rows.map fun (weight, row) =>
      (weight : ℤ) * row.value G S cap lo (coreProfile G Sᶜ x)).sum) < 0 := by
    apply sum_neg _ nonempty
    intro x hx
    exact checked _ (filter_subset _ _) (coreProfile_independent G ht _ x)
      (by rw [card_coreProfile_compl G S independent hx]; exact degreeLower x hx)
      (by rw [card_coreProfile_compl G S independent hx]; exact degreeBound x)
  have positive : (0 : ℤ) ≤ ∑ x ∈ S, (rows.map fun (weight, row) =>
      (weight : ℤ) * row.value G S cap lo (coreProfile G Sᶜ x)).sum := by
    clear checked negative
    induction rows with
    | nil => simp
    | cons head rows ih =>
      obtain ⟨weight, row⟩ := head
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg weight)
        (row.sum_value_nonneg G S independent degreeBound edgeBound bad)) ih
  exact (not_lt_of_ge positive) negative

end N5Reduction
