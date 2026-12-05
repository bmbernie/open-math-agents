import AnchoredSampling
import DegreeFourStarCoverage
import PinnedGraphRows

/-! Soundness of the restriction to pinned samples containing the entire star. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset
open scoped Classical

private def neighbors {n : ℕ} (A : AdjMatrix n) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => A v x = true

private theorem card_neighbors {n : ℕ} (A : AdjMatrix n) (v : Fin n) :
    (neighbors A v).card = degree A v := by
  rw [card_eq_sum_ones, neighbors, sum_filter]
  rfl

private theorem neighbors_sample_subset {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (i : Fin h) : (neighbors (sample A e) i).map e ⊆ neighbors A (e i) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

theorem degree_sample_le {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n) (i : Fin h) :
    degree (sample A e) i ≤ degree A (e i) := by
  simpa only [card_map, card_neighbors] using card_le_card (neighbors_sample_subset A e i)

private theorem neighbors_sample_eq {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (i : Fin h) (hd : degree (sample A e) i = degree A (e i)) :
    (neighbors (sample A e) i).map e = neighbors A (e i) := by
  exact eq_of_subset_of_card_le (neighbors_sample_subset A e i) (by simp [card_neighbors, hd])

theorem neighbor_in_full_sample {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (i : Fin h) (hd : degree (sample A e) i = degree A (e i)) {y : Fin n}
    (hy : A (e i) y = true) : ∃ j, e j = y := by
  have mem : y ∈ (neighbors (sample A e) i).map e := by
    rw [neighbors_sample_eq A e i hd]
    simp [neighbors, hy]
  obtain ⟨j, _, h⟩ := mem_map.mp mem
  exact ⟨j, h⟩

theorem eligible_sample {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (i : Fin h) (ha : Eligible A (e i)) (hd : degree (sample A e) i = 4) :
    Eligible (sample A e) i := by
  refine ⟨hd, ?_⟩
  intro x hne hx
  obtain ⟨y, hy, hxy⟩ := ha.2 (e x) (fun he => hne (e.injective he)) hx
  have eq := neighbors_sample_eq A e i (hd.trans ha.1.symm)
  have mem : y ∈ (neighbors (sample A e) i).map e := by
    rw [eq]
    simp [neighbors, hy]
  obtain ⟨j, hj, rfl⟩ := mem_map.mp mem
  exact ⟨j, by simpa [neighbors] using hj, hxy⟩

/-- A full star in a saturated triangle-free graph forces edges between
exterior vertices with complementary profiles on its neighbors. -/
def ComplementaryProfilesAdjacent {n : ℕ} (A : AdjMatrix n) (v : Fin n) : Prop :=
  ∀ x y, x ≠ y → x ≠ v → y ≠ v → A v x = false → A v y = false →
    (∀ z, A v z = true → A x z ≠ A y z) → A x y = true

def checkComplementaryProfilesAdjacent {n : ℕ} (A : AdjMatrix n) (v : Fin n) : Bool :=
  let outside := (List.finRange n).filter fun x => x != v && !A v x
  outside.all fun x => outside.all fun y =>
    (x == y) || A x y || (List.finRange n).any (fun z => A v z && (A x z == A y z))

theorem checkComplementaryProfilesAdjacent_eq {n : ℕ} (A : AdjMatrix n) (v : Fin n) :
    checkComplementaryProfilesAdjacent A v = true ↔ ComplementaryProfilesAdjacent A v := by
  simp only [checkComplementaryProfilesAdjacent, List.all_eq_true, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, ComplementaryProfilesAdjacent]
  constructor
  · intro h x y hxy hxv hyv hvx hvy hc
    rcases h x ⟨hxv, hvx⟩ y ⟨hyv, hvy⟩ with (same | edge) | ⟨r, hr, same⟩
    · exact False.elim (hxy same)
    · exact edge
    · exact False.elim (hc r hr same)
  · intro h x hx y hy
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    by_cases edge : A x y = true
    · exact Or.inl (Or.inr edge)
    refine Or.inr ?_
    by_contra! hc
    exact edge (h x y hxy hx.1 hy.1 hx.2 hy.2 hc)

instance {n : ℕ} (A : AdjMatrix n) (v : Fin n) : Decidable (ComplementaryProfilesAdjacent A v) :=
  decidable_of_iff (checkComplementaryProfilesAdjacent A v = true) (checkComplementaryProfilesAdjacent_eq A v)

theorem complementaryProfilesAdjacent_of_saturated {n : ℕ} (A : AdjMatrix n)
    (v : Fin n) (symm : Symmetric A) (tri : TriangleFree A)
    (saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true) :
    ComplementaryProfilesAdjacent A v := by
  intro x y hxy hxv hyv hvx hvy profiles
  cases edge : A x y with
  | true => rfl
  | false =>
    obtain ⟨u, hxu, hyu⟩ := saturated x y hxy edge
    have huv : v ≠ u := by
      intro h
      rw [← h, symm x v, hvx] at hxu
      contradiction
    have hvu : A v u = false := by
      cases adj : A v u with
      | true => exact False.elim (profiles u adj (hxu.trans hyu.symm))
      | false => rfl
    obtain ⟨z, hvz, huz⟩ := saturated v u huv hvu
    exact False.elim (profiles z hvz ((tri x u z hxu huz).trans (tri y u z hyu huz).symm))

theorem ComplementaryProfilesAdjacent.sample {n h : ℕ} {A : AdjMatrix n}
    (e : Fin h ↪ Fin n) (v : Fin h) (hd : degree (sample A e) v = degree A (e v))
    (property : ComplementaryProfilesAdjacent A (e v)) :
    ComplementaryProfilesAdjacent (sample A e) v := by
  intro x y hxy hxv hyv hvx hvy profiles
  apply property (e x) (e y) (fun h => hxy (e.injective h)) (fun h => hxv (e.injective h))
    (fun h => hyv (e.injective h)) hvx hvy
  intro z hz
  obtain ⟨i, rfl⟩ := neighbor_in_full_sample A e v hd hz
  exact profiles i hz

theorem ComplementaryProfilesAdjacent.relabel {n : ℕ} {A : AdjMatrix n}
    (p : Fin n ≃ Fin n) (v : Fin n) (property : ComplementaryProfilesAdjacent A (p v)) :
    ComplementaryProfilesAdjacent (relabel A p) v := by
  intro x y hxy hxv hyv hvx hvy profiles
  apply property (p x) (p y) (fun h => hxy (p.injective h)) (fun h => hxv (p.injective h))
    (fun h => hyv (p.injective h)) hvx hvy
  intro z hz
  have mapped : Erdos23Enumeration.relabel A p v (p.symm z) = true := by
    simpa [Erdos23Enumeration.relabel] using hz
  simpa only [Erdos23Enumeration.relabel, p.apply_symm_apply] using profiles (p.symm z) mapped

/-- The size of a vertex's profile on the four neighbors of the center. -/
def starProfileSize {n : ℕ} (A : AdjMatrix n) (v x : Fin n) : ℕ :=
  ((univ.filter fun y => A v y = true).filter fun y => A x y = true).card

private def nonneighbors {n : ℕ} (A : AdjMatrix n) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun x => x ≠ v ∧ A v x = false

def starProfileCount {n : ℕ} (A : AdjMatrix n) (v : Fin n) (size : ℕ) : ℕ :=
  ((nonneighbors A v).filter fun x => starProfileSize A v x = size).card

/-- The total number of incidences beyond one per outside vertex. -/
def starExcess {n : ℕ} (A : AdjMatrix n) (v : Fin n) : ℕ :=
  ∑ x ∈ nonneighbors A v, (starProfileSize A v x - 1)

def starDegreeMass {n : ℕ} (A : AdjMatrix n) (v : Fin n) : ℕ :=
  ∑ x ∈ univ.filter (fun x => A v x = true), degree A x

theorem starDegreeMass_eq {n : ℕ} {A : AdjMatrix n} {v : Fin n}
    (hs : Symmetric A) (hl : Loopless A) (ht : TriangleFree A) (ha : Eligible A v) :
    starDegreeMass A v = 4 + (n - 5) + starExcess A v := by
  let N := neighbors A v
  let U := nonneighbors A v
  have notNeighbor : v ∉ N := by simp [N, neighbors, hl v]
  have cardN : N.card = 4 := (card_neighbors A v).trans ha.1
  have compl : (insert v N)ᶜ = U := by
    ext x
    cases h : A v x <;> simp [U, N, nonneighbors, neighbors, h]
  have cardU : U.card = n - 5 := by
    rw [← compl, card_compl, card_insert_of_notMem notNeighbor, cardN, Fintype.card_fin]
  have sumIncident : starDegreeMass A v = ∑ x, starProfileSize A v x := by
    unfold starDegreeMass degree starProfileSize
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [card_eq_sum_ones]
    simp only [sum_filter]
    apply sum_congr rfl
    intro y _
    rw [hs x y]
  have center : starProfileSize A v v = 4 := by
    unfold starProfileSize
    change (N.filter (fun y => A v y = true)).card = 4
    have eq : N.filter (fun y => A v y = true) = N := by
      ext y
      simp [N, neighbors]
    rw [eq, cardN]
  have neighbor (x : Fin n) (hx : x ∈ N) : starProfileSize A v x = 0 := by
    change (N.filter (fun y => A x y = true)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hxy
    have hvx : A v x = true := (mem_filter.mp hx).2
    have hvy : A v y = true := (mem_filter.mp hy).2
    exact Bool.false_ne_true ((ht v x y hvx hxy).symm.trans hvy)
  have outside (x : Fin n) (hx : x ∈ U) : starProfileSize A v x = 1 + (starProfileSize A v x - 1) := by
    obtain ⟨hn, hnx⟩ := (mem_filter.mp hx).2
    obtain ⟨y, h1, h2⟩ := ha.2 x hn hnx
    have positive : 0 < starProfileSize A v x := card_pos.mpr ⟨y, by simp [h1, h2]⟩
    omega
  have split : (∑ x ∈ insert v N, starProfileSize A v x) + (∑ x ∈ U, starProfileSize A v x) =
      ∑ x, starProfileSize A v x := by
    rw [← sum_union (by rw [← compl]; exact disjoint_compl_right), ← compl, union_compl]
  have inside : (∑ x ∈ insert v N, starProfileSize A v x) = 4 := by
    rw [sum_insert notNeighbor, center, sum_eq_zero (fun x hx => neighbor x hx), add_zero]
  rw [sumIncident, ← split, inside, sum_congr rfl outside, sum_add_distrib, sum_const, nsmul_eq_mul,
    mul_one, cardU]
  simp [starExcess, U, Nat.add_assoc]

theorem starProfileSize_sample {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (v x : Fin h) (hd : degree (sample A e) v = degree A (e v)) :
    starProfileSize (sample A e) v x = starProfileSize A (e v) (e x) := by
  change ((neighbors (sample A e) v).filter fun y => A (e x) (e y) = true).card =
    ((neighbors A (e v)).filter fun y => A (e x) y = true).card
  have hm : ((neighbors (sample A e) v).filter fun y => A (e x) (e y) = true).map e =
      (neighbors A (e v)).filter (fun y => A (e x) y = true) := by
    change ((neighbors (sample A e) v).filter ((fun y => A (e x) y = true) ∘ e)).map e = _
    rw [← filter_map, neighbors_sample_eq A e v hd]
  exact (card_map _).symm.trans (congrArg Finset.card hm)

def starLabelCount {h : ℕ} (B : AdjMatrix h) (v : Fin h) (profile : Fin h → Bool) : ℕ :=
  ((univ.filter fun i => B v i = true).filter fun i => profile i = true).card

theorem starLabelCount_eq {n h : ℕ} (A : AdjMatrix n) (hs : Symmetric A) (e : Fin h ↪ Fin n)
    (v : Fin h) (x : Fin n) (hd : degree (sample A e) v = degree A (e v)) :
    starLabelCount (sample A e) v (rootProfile A e x) = starProfileSize A (e v) x := by
  let hit (y : Fin n) := A x y = true
  have definition : (fun i => rootProfile A e x i = true) = hit ∘ e := by
    funext i
    rw [rootProfile, hs (e i) x]
    rfl
  change ((neighbors (sample A e) v).filter (fun i => rootProfile A e x i = true)).card =
    ((neighbors A (e v)).filter hit).card
  have eq : (neighbors (sample A e) v).filter (fun i => rootProfile A e x i = true) =
      (neighbors (sample A e) v).filter (hit ∘ e) := by
    ext i
    simp only [mem_filter]
    rw [congrFun definition i]
  rw [eq, ← card_map e, ← filter_map, neighbors_sample_eq A e v hd]

theorem sum_starProfileCount {n : ℕ} (A : AdjMatrix n) (v : Fin n) (size : ℕ) :
    (starProfileCount A v size : ℤ) =
      ∑ x, if x ≠ v ∧ A v x = false ∧ starProfileSize A v x = size then 1 else 0 := by
  rw [starProfileCount, nonneighbors, card_eq_sum_ones, Nat.cast_sum]
  simp only [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hv : x = v <;> by_cases ha : A v x = false <;>
    by_cases hz : starProfileSize A v x = size <;> simp [hv, ha, hz]

theorem starExcess_eq_counts {n : ℕ} {A : AdjMatrix n} {v : Fin n} (ha : Eligible A v) :
    starExcess A v = starProfileCount A v 2 + 2 * starProfileCount A v 3 +
      3 * starProfileCount A v 4 := by
  have sizeBound (x : Fin n) : starProfileSize A v x ≤ 4 := by
    calc
      _ ≤ (neighbors A v).card := card_le_card (filter_subset _ _)
      _ = 4 := (card_neighbors A v).trans ha.1
  apply (Int.ofNat_inj).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sum_starProfileCount, mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  unfold starExcess nonneighbors
  rw [Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hv : x = v
  · simp [hv]
  by_cases hA : A v x = false
  · obtain ⟨y, h1, h2⟩ := ha.2 x hv hA
    have low : 0 < starProfileSize A v x := by
      apply card_pos.mpr
      refine ⟨y, ?_⟩
      simp [h1, h2]
    have high := sizeBound x
    cases eq : starProfileSize A v x with
    | zero => omega
    | succ z =>
      rw [eq] at high
      have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      rcases hz with rfl | rfl | rfl | rfl <;> simp [hv, hA]
  · simp [hv, hA]

theorem oneExcessCases {n : ℕ} {A : AdjMatrix n} {v : Fin n} (eligible : Eligible A v)
    (small : starExcess A v ≤ 1) :
    (∀ x, x ≠ v → A v x = false → starProfileSize A v x = 1) ∨
    ∃ y, y ≠ v ∧ A v y = false ∧ starProfileSize A v y = 2 ∧
      ∀ x, x ≠ v → x ≠ y → A v x = false → starProfileSize A v x = 1 := by
  let S := nonneighbors A v
  let f (x : Fin n) := starProfileSize A v x - 1
  have positive (x : Fin n) (hx : x ∈ S) : 0 < starProfileSize A v x := by
    have hh := (mem_filter.mp hx).2
    obtain ⟨z, hz, hxz⟩ := eligible.2 x hh.1 hh.2
    exact card_pos.mpr ⟨z, by simp [hz, hxz]⟩
  by_cases h : ∀ x ∈ S, starProfileSize A v x = 1
  · exact Or.inl (fun x hx ha => h x (mem_filter.mpr ⟨mem_univ _, hx, ha⟩))
  · push Not at h
    obtain ⟨y, hy, hsize⟩ := h
    have py := positive y hy
    have endSum : (∑ x ∈ S, f x) ≤ 1 := small
    have solo : f y ≤ ∑ x ∈ S, f x := single_le_sum (fun x _ => Nat.zero_le (f x)) hy
    have two : starProfileSize A v y = 2 := by
      change starProfileSize A v y - 1 ≤ ∑ x ∈ S, f x at solo
      omega
    have hy' := (mem_filter.mp hy).2
    refine Or.inr ⟨y, hy'.1, hy'.2, two, ?_⟩
    intro x hv hn ha
    have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, hv, ha⟩
    have pe := positive x hx
    have sub : ({x, y} : Finset (Fin n)) ⊆ S := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · obtain rfl := mem_singleton.mp hz
        exact hy
    have both := sum_le_sum_of_subset (f := f) sub
    rw [sum_pair hn] at both
    change (starProfileSize A v x - 1) + (starProfileSize A v y - 1) ≤ ∑ z ∈ S, f z at both
    omega

private theorem nonneighbors_sample_subset {n h : ℕ} (A : AdjMatrix n)
    (e : Fin h ↪ Fin n) (v : Fin h) :
    (nonneighbors (sample A e) v).map e ⊆ nonneighbors A (e v) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  have hx' : x ≠ v ∧ A (e v) (e x) = false := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, fun ee => hx'.1 (e.injective ee), hx'.2⟩

theorem starProfileCount_sample_le {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (v : Fin h) (size : ℕ) (hd : degree (sample A e) v = degree A (e v)) :
    starProfileCount (sample A e) v size ≤ starProfileCount A (e v) size := by
  unfold starProfileCount
  rw [← card_map e]
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  have hmem := nonneighbors_sample_subset A e v (mem_map.mpr ⟨x, (mem_filter.mp hx).1, rfl⟩)
  have hsize := (starProfileSize_sample A e v x hd).symm.trans (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨hmem, hsize⟩

theorem starExcess_sample_le {n h : ℕ} (A : AdjMatrix n) (e : Fin h ↪ Fin n)
    (v : Fin h) (hd : degree (sample A e) v = degree A (e v)) :
    starExcess (sample A e) v ≤ starExcess A (e v) := by
  unfold starExcess
  let excess (x : Fin n) : ℕ := starProfileSize A (e v) x - 1
  calc
    _ = ∑ x ∈ nonneighbors (sample A e) v, excess (e x) :=
      sum_congr rfl fun x _ => congrArg (· - 1) (starProfileSize_sample A e v x hd)
    _ = ∑ x ∈ (nonneighbors (sample A e) v).map e, excess x := (sum_map _ _ _).symm
    _ ≤ _ := sum_le_sum_of_subset (nonneighbors_sample_subset A e v)

private theorem sample_inverse {n : ℕ} (A : AdjMatrix n) (p : Fin n ≃ Fin n) :
    sample (relabel A p) p.symm.toEmbedding = A := by
  funext x y
  simp [sample, relabel]

theorem starProfileCount_relabel {n : ℕ} (A : AdjMatrix n) (p : Fin n ≃ Fin n)
    (v : Fin n) (size : ℕ) : starProfileCount (relabel A p) v size = starProfileCount A (p v) size := by
  apply le_antisymm
  · exact starProfileCount_sample_le A p.toEmbedding v size (degree_relabel A p v)
  · simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, sample_inverse]
      using starProfileCount_sample_le (relabel A p) p.symm.toEmbedding (p v) size
        (degree_relabel (relabel A p) p.symm (p v))

theorem starExcess_relabel {n : ℕ} (A : AdjMatrix n) (p : Fin n ≃ Fin n)
    (v : Fin n) : starExcess (relabel A p) v = starExcess A (p v) := by
  apply le_antisymm
  · exact starExcess_sample_le A p.toEmbedding v (degree_relabel A p v)
  · simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, sample_inverse]
      using starExcess_sample_le (relabel A p) p.symm.toEmbedding (p v)
        (degree_relabel (relabel A p) p.symm (p v))

/-- An induced sample through the given vertex can include all four neighbors. -/
theorem exists_sample_degree_four {n h : ℕ} (A : AdjMatrix n) (loopless : Loopless A)
    (v : Fin n) (hd : degree A v = 4) (room : 5 ≤ h + 1) (fit : h + 1 ≤ n) :
    ∃ e : Fin (h + 1) ↪ Fin n, e 0 = v ∧ degree (sample A e) 0 = 4 := by
  let S := insert v (neighbors A v)
  have out : v ∉ neighbors A v := by simp [neighbors, loopless v]
  have cardS : S.card = 5 := by simp [S, card_insert_of_notMem out, card_neighbors, hd]
  let t : Fin 5 ≃ ↥S := (Finset.equivFinOfCardEq cardS).symm
  let i := t.symm ⟨v, mem_insert_self _ _⟩
  let perm := (Equiv.swap 0 i).trans t
  let root : Fin 5 ↪ Fin n := perm.toEmbedding.trans (Function.Embedding.subtype _)
  have rootZero : root 0 = v := by simp [root, perm, i]
  let W := ↥(Set.range root)ᶜ
  have sizeW : Fintype.card W = n - 5 := by
    simp only [W, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
  obtain ⟨outside⟩ : Nonempty (Fin ((h + 1) - 5) ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, sizeW]; omega)
  let k := (h + 1) - 5
  let cast : Fin (h + 1) ↪ Fin (5 + k) := Fin.castLEEmb (by dsimp [k]; omega)
  let e := cast.trans (AnchoredSampling.append root outside)
  have eZero : e 0 = v := by
    change AnchoredSampling.append root outside (Fin.castAdd k (0 : Fin 5)) = v
    rw [AnchoredSampling.append_left, rootZero]
  have embedNeighbors : neighbors A v ⊆ (neighbors (sample A e) 0).map e := by
    intro y hy
    let j := perm.symm ⟨y, mem_insert_of_mem hy⟩
    let l : Fin (h + 1) := ⟨j.val, by omega⟩
    have ej : e l = y := by
      change AnchoredSampling.append root outside (Fin.castAdd k j) = y
      rw [AnchoredSampling.append_left]
      simp [root, j]
    apply mem_map.mpr
    refine ⟨l, ?_, ej⟩
    simpa [neighbors, sample, eZero, ej] using hy
  have reverse := neighbors_sample_subset A e 0
  rw [eZero] at reverse
  have equ := Subset.antisymm reverse embedNeighbors
  refine ⟨e, eZero, ?_⟩
  have equality := congrArg Finset.card equ
  simpa only [card_map, card_neighbors, hd] using equality

/-- A pinned certificate can give zero weight to samples missing part of the
star and need only be checked on eligible rooted representatives. -/
theorem contradiction {n h : ℕ} {A : AdjMatrix n} (v : Fin n)
    (symm : Symmetric A) (loopless : Loopless A) (triangleFree : TriangleFree A)
    (ha : Eligible A v) (room : 5 ≤ h + 1) (fit : h + 1 ≤ n)
    {words : List ℕ} (cover : CoversEligible (h + 1) (by omega) words)
    (shape : AdjMatrix (h + 1) → Prop)
    (shape_relabel : ∀ B (p : Equiv.Perm (Fin (h + 1))), p 0 = 0 →
      shape B → shape (relabel B p))
    (shape_sample : ∀ e : Fin (h + 1) ↪ Fin n, e 0 = v →
      degree (sample A e) 0 = 4 → shape (sample A e))
    (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ B (p : Equiv.Perm (Fin (h + 1))), p 0 = 0 → score (relabel B p) = score B)
    (zero : ∀ B, degree B 0 < 4 → score B = 0)
    (checked : ∀ word ∈ words, shape (matrix (h + 1) word) → score (matrix (h + 1) word) < 0)
    (nonneg : 0 ≤ pinnedSampleSum v (fun e => score (sample A e))) : False := by
  have neg (e : Fin (h + 1) ↪ Fin n) (ev : e 0 = v) (hd : degree (sample A e) 0 = 4) :
      score (sample A e) < 0 := by
    have eligible := eligible_sample A e 0 (ev.symm ▸ ha) hd
    obtain ⟨word, hw, p, hp, eq⟩ := cover (sample A e) (sample_symm symm e)
      (sample_loopless loopless e) (sample_triangleFree triangleFree e) 0 eligible
    have good := shape_relabel (sample A e) p hp (shape_sample e ev hd)
    rw [eq] at good
    rw [← invariant (sample A e) p hp, eq]
    exact checked word hw good
  obtain ⟨e₀, h₀, hd₀⟩ := exists_sample_degree_four A loopless v ha.1 room fit
  have hsum : pinnedSampleSum v (fun e => score (sample A e)) < 0 := by
    unfold pinnedSampleSum
    apply sum_neg'
    · intro e _
      by_cases hv : e 0 = v
      · rw [if_pos hv]
        by_cases hd : degree (sample A e) 0 = 4
        · exact (neg e hv hd).le
        · have le := degree_sample_le A e 0
          rw [hv, ha.1] at le
          exact (zero _ (lt_of_le_of_ne le hd)).le
      · simp [hv]
    · exact ⟨e₀, mem_univ _, by simpa [h₀] using neg e₀ h₀ hd₀⟩
  exact hsum.not_ge nonneg

/-- Pointwise support at a full-degree prefix persists under all pinned
extensions of a specified degree-four sample. -/
theorem pinned_raw_zero_of_degree_lt {h s : ℕ}
    (B : AdjMatrix (h + 1)) (hd : degree B 0 < 4) (raw : AdjMatrix (s + 1) → ℤ)
    (zero : ∀ C, degree C 0 < 4 → raw C = 0) :
    pinnedSampleSum 0 (fun e : Fin (s + 1) ↪ Fin (h + 1) => raw (sample B e)) = 0 := by
  unfold pinnedSampleSum
  apply sum_eq_zero
  intro e _
  by_cases he : e 0 = 0
  · rw [if_pos he]
    apply zero
    have h := degree_sample_le B e 0
    rw [he] at h
    exact h.trans_lt hd
  · rw [if_neg he]

/-- A pinned row carrying the extra hypotheses used by the star certificate. -/
structure SupportedRow (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) where
  order : ℕ
  fits : order ≤ h
  raw : AdjMatrix (order + 1) → ℤ
  supported : ∀ B, degree B 0 < 4 → raw B = 0
  nonnegative (A : AdjMatrix n) (v : Fin n) (facts : context A v) :
    0 ≤ pinnedSampleSum v (fun e => raw (sample A e))

/-- Root-pattern support implies full-star support whenever the pattern contains
all four edges at the pinned vertex. -/
theorem supported_of_pattern {k r word : ℕ}
    (rootDegree : degree (matrix (k + 1) word) 0 = 4)
    (raw : AdjMatrix ((k + 1) + r) → ℤ)
    (zero : ∀ B : AdjMatrix ((k + 1) + r),
      ¬ rootMatches word (sample B (Fin.castAddEmb r)) → raw B = 0) :
    ∀ B, degree B ⟨0, by omega⟩ < 4 → raw B = 0 := by
  intro B hd
  apply zero
  intro matched
  have graph : sample B (Fin.castAddEmb r) = matrix (k + 1) word := funext fun i =>
    funext fun j => matched i j
  have bound := degree_sample_le B (Fin.castAddEmb r) 0
  change degree (sample B (Fin.castAddEmb r)) 0 ≤ degree B ⟨0, by omega⟩ at bound
  rw [graph, rootDegree] at bound
  omega

noncomputable def SupportedRow.score {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) : AdjMatrix (h + 1) → ℤ :=
  hostLift (Fin.castLEEmb (Nat.succ_le_succ row.fits)) row.raw

theorem SupportedRow.score_nonnegative {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) (A : AdjMatrix n) (v : Fin n) (facts : context A v) :
    0 ≤ pinnedSampleSum v (fun e : Fin (h + 1) ↪ Fin n => row.score (sample A e)) := by
  rw [SupportedRow.score, sum_pinnedHostLift A v row.fits row.raw]
  exact mul_nonneg (Int.natCast_nonneg _) (row.nonnegative A v facts)

noncomputable def scoreRows {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 1)) : ℤ :=
  pinnedAverage (fun C => (rows.map fun (w, row) => (w : ℤ) * row.score C).sum) B

theorem scoreRows_nonnegative {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (A : AdjMatrix n) (v : Fin n)
    (facts : context A v) :
    0 ≤ pinnedSampleSum v (fun e : Fin (h + 1) ↪ Fin n => scoreRows rows (sample A e)) := by
  apply pinnedAverage_nonnegative
  induction rows with
  | nil => simp [pinnedSampleSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [List.map_cons, List.sum_cons, pinnedSampleSum_add, pinnedSampleSum_mul]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (row.score_nonnegative A v facts)) ih

theorem scoreRows_supported {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 1)) (hd : degree B 0 < 4) :
    scoreRows rows B = 0 := by
  unfold scoreRows pinnedAverage
  induction rows with
  | nil => simp [pinnedSampleSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [List.map_cons, List.sum_cons, pinnedSampleSum_add, pinnedSampleSum_mul, ih, add_zero]
    rw [SupportedRow.score, sum_pinnedHostLift B 0 row.fits row.raw,
      pinned_raw_zero_of_degree_lt B hd row.raw row.supported, mul_zero, mul_zero]

/-- Evaluate the smaller pinned samples directly and count their completions. -/
def scoreRowsExec {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 1)) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * ((h - row.order).descFactorial (h - row.order) : ℤ) *
    pinnedSumSamples 0 (fun e => row.raw (sample B e))).sum

theorem scoreRowsExec_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 1)) :
    scoreRowsExec rows B = scoreRows rows B := by
  induction rows with
  | nil => simp [scoreRowsExec, scoreRows, pinnedAverage, pinnedSampleSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [scoreRowsExec, scoreRows, pinnedAverage, List.map_cons, List.sum_cons,
      pinnedSampleSum_add, pinnedSampleSum_mul] at ih ⊢
    rw [ih, SupportedRow.score, sum_pinnedHostLift B 0 row.fits row.raw, pinnedSumSamples_eq]
    rw [show (h + 1) - (row.order + 1) = h - row.order by omega, mul_assoc]

end Erdos23Catalogue.DegreeFourStarCoverage
