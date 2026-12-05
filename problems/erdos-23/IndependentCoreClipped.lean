import IndependentCoreLocalSwitch

/-! Switch a vertex of the independent side together with its profitable core neighbors. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem degreeOn_parts (G : SimpleGraph V) (S : Finset V) (x : V) :
    degreeOn G S x + degreeOn G Sᶜ x = G.degree x := by
  unfold degreeOn
  rw [sum_add_sum_compl, ← Erdos23Dense.degreeOn_eq_degree]
  rfl

theorem core_edges_and_degrees (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ a ∈ S, G.degree a) + (G.induce (Sᶜ : Finset V)).edgeFinset.card =
      G.edgeFinset.card := by
  have h := coreProfile_edge_count G S ind
  change 2 * (∑ a ∈ S, (coreProfile G Sᶜ a).card) + (∑ x ∈ Sᶜ, degreeOn G Sᶜ x) = _ at h
  rw [induced_degree_sum] at h
  have degrees : (∑ a ∈ S, (coreProfile G Sᶜ a).card) = ∑ a ∈ S, G.degree a :=
    sum_congr rfl (fun _ ha => card_coreProfile_compl G S ind ha)
  rw [degrees] at h
  omega

theorem complementary_degree_sum (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ Sᶜ, degreeOn G S x) = ∑ a ∈ S, G.degree a := by
  unfold degreeOn
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← card_coreProfile_compl G S ind ha, coreProfile, card_filter]
  exact sum_congr rfl (fun x _ => by simp [w, G.adj_comm x a])

noncomputable def coreMixedGain (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  degreeOn G Sᶜ x + 2 - degreeOn G S x

theorem core_clipped_profile (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (bad : ∀ c, 52 ≤ loss G c univ) {a : V} (ha : a ∈ S) :
    26 + (∑ x ∈ coreProfile G Sᶜ a, coreMixedGain G S x) ≤
      (G.induce (Sᶜ : Finset V)).edgeFinset.card + G.degree a := by
  let T := Sᶜ
  let W := coreProfile G T a
  let A := W.filter (fun x => 0 < coreMixedGain G S x)
  have subW : A ⊆ W := filter_subset _ _
  have subT : A ⊆ T := subW.trans (filter_subset _ _)
  have indA (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : ¬ G.Adj x y :=
    coreProfile_independent G tf T a x (subW hx) y (subW hy)
  have indS' (x : V) (hx : x ∈ S.erase a) (y : V) (hy : y ∈ S.erase a) : ¬ G.Adj x y :=
    ind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  have dis : Disjoint (S.erase a) A :=
    (disjoint_compl_right.mono_right subT).mono_left (erase_subset _ _)
  have switch := Erdos23Dense.cut_switch_independent G (S.erase a) A indS' indA dis
  have badSide := bad (Erdos23Dense.side ((S.erase a) ∪ A))
  have removed := sum_erase_add (s := S) (fun x => G.degree x) ha
  have splitS := core_edges_and_degrees G S ind
  have splitA : (∑ x ∈ A, degreeOn G S x) + (∑ x ∈ A, degreeOn G T x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => degreeOn_parts G S x)
  have stripped : (∑ x ∈ A, degreeOn G (S.erase a) x) + A.card =
      ∑ x ∈ A, degreeOn G S x := by
    have one (x : V) (hx : x ∈ A) : degreeOn G (S.erase a) x + 1 = degreeOn G S x := by
      have adj := (mem_filter.mp (subW hx)).2
      have term : w G x a = 1 := by simp [w, adj.symm]
      have h := sum_erase_add (s := S) (w G x) ha
      rw [term] at h
      exact h
    have h := sum_congr (s₁ := A) rfl one
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using h
  have clipped : (∑ x ∈ W, coreMixedGain G S x) = ∑ x ∈ A, coreMixedGain G S x := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    split
    · rfl
    · omega
  have gain : (∑ x ∈ A, coreMixedGain G S x) + ∑ x ∈ A, degreeOn G S x =
      (∑ x ∈ A, degreeOn G T x) + 2*A.card := by
    have point (x : V) (hx : x ∈ A) :
        coreMixedGain G S x + degreeOn G S x = degreeOn G T x + 2 := by
      have h : 0 < coreMixedGain G S x := (mem_filter.mp hx).2
      change 0 < degreeOn G T x + 2 - degreeOn G S x at h
      change (degreeOn G T x + 2 - degreeOn G S x) + degreeOn G S x = degreeOn G T x + 2
      omega
    have h := sum_congr (s₁ := A) rfl point
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
    omega
  change 26 + (∑ x ∈ W, coreMixedGain G S x) ≤ _ at ⊢
  rw [clipped]
  omega

theorem core_clipped_sum (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    26*S.card + (∑ x ∈ Sᶜ, degreeOn G S x * coreMixedGain G S x) ≤
      S.card*(G.induce (Sᶜ : Finset V)).edgeFinset.card + ∑ a ∈ S, G.degree a := by
  have summed := sum_le_sum (s := S) (fun _ ha => core_clipped_profile G S tf ind bad ha)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at summed
  have incidence : (∑ a ∈ S, ∑ x ∈ coreProfile G Sᶜ a, coreMixedGain G S x) =
      ∑ x ∈ Sᶜ, degreeOn G S x * coreMixedGain G S x := by
    simp_rw [coreProfile, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [degreeOn, sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases adj : G.Adj a x <;> simp [w, adj, G.adj_comm x a]
  rw [incidence] at summed
  omega

theorem bounds_of_single_switch (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (bad : ∀ c, 52 ≤ loss G c univ) {x : V} (hx : x ∈ Sᶜ) :
    26 + degreeOn G Sᶜ x ≤ (G.induce (Sᶜ : Finset V)).edgeFinset.card + degreeOn G S x := by
  have free : ∀ y ∈ ({x} : Finset V), ∀ z ∈ ({x} : Finset V), ¬ G.Adj y z := by simp
  have sw := independentCore_switch_bound G S {x} ind free (singleton_subset_iff.mpr hx) bad
  rw [sum_singleton, sum_singleton, ← degreeOn_parts G S x] at sw
  omega

private theorem clipped26_point : ∀ b x : Fin 10,
    b.val ≤ 4 → b.val ≤ x.val → b.val + x.val ≤ 9 →
    5*b.val ≤ x.val*(b.val+2-x.val) + 3*x.val := by decide +kernel

theorem clipped27_point : ∀ b x : Fin 10,
    b.val ≤ 5 → b.val ≤ x.val+1 → b.val + x.val ≤ 9 →
    5*b.val ≤ x.val*(b.val+2-x.val) + 2*x.val + 5 := by decide +kernel

theorem independentCore_26_edge_lower (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 26) :
    91 ≤ G.edgeFinset.card := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  have point (y : V) (hy : y ∈ T) : 5*b y ≤ x y*coreMixedGain G S y + 3*x y := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    have total : b y + x y ≤ 9 := by
      have h := degreeOn_parts G S y
      have := cap y
      change x y + b y = G.degree y at h
      omega
    have side : b y ≤ x y := by
      change 26 + b y ≤ 26 + x y at sw
      omega
    have bound : b y ≤ 4 := by omega
    exact clipped26_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ bound side total
  have summed := sum_le_sum (s := T) point
  have core := induced_degree_sum G T
  rw [edges] at core
  simp only [sum_add_distrib, ← mul_sum] at summed
  change 5*(∑ y ∈ T, b y) ≤ (∑ y ∈ T, x y*coreMixedGain G S y) + 3*(∑ y ∈ T, x y) at summed
  have side := complementary_degree_sum G S ind
  change (∑ y ∈ T, x y) = ∑ a ∈ S, G.degree a at side
  have balance := core_edges_and_degrees G S ind
  rw [edges] at balance
  have bounded := core_clipped_sum G S tf ind bad
  rw [edges] at bounded
  change (∑ y ∈ T, b y) = 52 at core
  change 26*S.card + (∑ y ∈ T, x y*coreMixedGain G S y) ≤ S.card*26 + ∑ a ∈ S, G.degree a at bounded
  omega

theorem independentCore_27_edge_lower (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27) :
    90 ≤ G.edgeFinset.card := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  have order : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have point (y : V) (hy : y ∈ T) : 5*b y ≤ x y*coreMixedGain G S y + 2*x y + 5 := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ 27+x y at sw
    have total : b y + x y ≤ 9 := by
      have h := degreeOn_parts G S y
      have := cap y
      change x y + b y = G.degree y at h
      omega
    have side : b y ≤ x y+1 := by omega
    have bound : b y ≤ 5 := by omega
    exact clipped27_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ bound side total
  have summed := sum_le_sum (s := T) point
  have core := induced_degree_sum G T
  rw [edges] at core
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, order] at summed
  change 5*(∑ y ∈ T, b y) ≤ (∑ y ∈ T, x y*coreMixedGain G S y) + 2*(∑ y ∈ T, x y) + 70 at summed
  have side := complementary_degree_sum G S ind
  change (∑ y ∈ T, x y) = ∑ a ∈ S, G.degree a at side
  have balance := core_edges_and_degrees G S ind
  rw [edges] at balance
  have bounded := core_clipped_sum G S tf ind bad
  rw [edges, size] at bounded
  change (∑ y ∈ T, b y) = 54 at core
  change 26*11 + (∑ y ∈ T, x y*coreMixedGain G S y) ≤ 11*27 + ∑ a ∈ S, G.degree a at bounded
  omega

private def clippedExcess26 (b x : ℕ) : ℕ := x*(b+2-x) + 3*x - 5*b

private def degreeType (b x b' x' : ℕ) : ℕ := if b = b' ∧ x = x' then 1 else 0

private theorem clipped26_moments : ∀ b x : Fin 10,
    b.val ≤ 4 → b.val ≤ x.val → b.val+x.val ≤ 9 → 4 ≤ b.val+x.val →
    let z := clippedExcess26 b x
    let q := degreeType b x 2 2
    let r := degreeType b x 3 5
    let t := degreeType b x 3 6
    z ≤ 4 →
      x.val.choose 2 + 10 ≤ 4*x.val + (4-b.val) + q ∧
      x.val*(x.val-b.val) + 20 ≤ 5*x.val + 5*(4-b.val) + 3*t ∧
      x.val + 3*q ≤ 5+t ∧
      3*t ≤ z ∧
      (z = 0 →
        x.val.choose 2 + 10+r ≤ 4*x.val + (4-b.val) + q ∧
        2*x.val + 3*(4-b.val) ≤ 10+4*r) := by decide +kernel

private theorem moments26_of_degrees {α : Type*} (T : Finset α) (size : T.card = 14)
    (b x : α → ℕ) {H : ℕ} (hcases : H = 65 ∨ H = 66)
    (regular : ∀ y ∈ T, b y ≤ 4 ∧ b y ≤ x y ∧ b y+x y ≤ 9 ∧ 4 ≤ b y+x y)
    (bSum : (∑ y ∈ T, b y) = 52) (xSum : (∑ y ∈ T, x y) = H)
    (gain : (∑ y ∈ T, (x y)*(b y+2-x y)) ≤ H) :
    (H = 65 → (∑ y ∈ T, (x y).choose 2) ≤ 124 ∧ (∑ y ∈ T, x y*(x y-b y)) ≤ 65) ∧
    (H = 66 → (∑ y ∈ T, (x y).choose 2) ≤ 129 ∧ (∑ y ∈ T, x y*(x y-b y)) ≤ 73) := by
  let z (y : α) := clippedExcess26 (b y) (x y)
  let q (y : α) := degreeType (b y) (x y) 2 2
  let r (y : α) := degreeType (b y) (x y) 3 5
  let t (y : α) := degreeType (b y) (x y) 3 6
  let deficit (y : α) := 4 - b y
  have dSum : (∑ y ∈ T, deficit y) = 4 := by
    have h := sum_congr (s₁ := T) rfl fun y hy => Nat.sub_add_cancel (regular y hy).1
    change (∑ y ∈ T, (deficit y + b y)) = ∑ _y ∈ T, 4 at h
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, bSum, size] at h
    omega
  have zSum : (∑ y ∈ T, z y) + 260 = (∑ y ∈ T, x y*(b y+2-x y)) +3*H := by
    have localEq (y : α) (hy : y ∈ T) : z y + 5*b y = x y*(b y+2-x y)+3*x y := by
      obtain ⟨h₁,h₂,h₃,_⟩ := regular y hy
      exact Nat.sub_add_cancel (clipped26_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃)
    have h := sum_congr (s₁ := T) rfl localEq
    simp only [sum_add_distrib, ← mul_sum, bSum, xSum] at h
    exact h
  have zBudget : (∑ y ∈ T, z y) ≤ 4 := by omega
  have each (y : α) (hy : y ∈ T) :
      (x y).choose 2 + 10 ≤ 4*x y + deficit y + q y ∧
      x y*(x y-b y) + 20 ≤ 5*x y + 5*deficit y + 3*t y ∧
      x y + 3*q y ≤ 5+t y ∧
      3*t y ≤ z y ∧
      (z y = 0 → (x y).choose 2+10+r y ≤ 4*x y+deficit y+q y ∧
        2*x y+3*deficit y ≤ 10+4*r y) := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := regular y hy
    have zle : z y ≤ ∑ w ∈ T, z w :=
      single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hy
    exact clipped26_moments ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄ (zle.trans zBudget)
  have numHigh := sum_le_sum (s := T) fun y hy => (each y hy).2.2.2.1
  simp only [← mul_sum] at numHigh
  have qbound := sum_le_sum (s := T) fun y hy => (each y hy).2.2.1
  have sbound := sum_le_sum (s := T) fun y hy => (each y hy).2.1
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size, dSum, xSum]
    at qbound sbound
  constructor
  · intro h65
    have zero (y : α) (hy : y ∈ T) : z y = 0 := by
      have zle : z y ≤ ∑ w ∈ T, z w :=
        single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hy
      omega
    have pbound := sum_le_sum (s := T) fun y hy => ((each y hy).2.2.2.2 (zero y hy)).1
    have rbound := sum_le_sum (s := T) fun y hy => ((each y hy).2.2.2.2 (zero y hy)).2
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size, dSum, xSum]
      at pbound rbound
    omega
  · intro h66
    have pbound := sum_le_sum (s := T) fun y hy => (each y hy).1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size, dSum, xSum] at pbound
    omega

theorem independentCore_26_cross_moments (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minimum : ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 26)
    (m : G.edgeFinset.card = 91 ∨ G.edgeFinset.card = 92) :
    let T := Sᶜ
    let P := ∑ y ∈ T, (degreeOn G S y).choose 2
    let E := ∑ y ∈ T, degreeOn G S y*(degreeOn G S y-degreeOn G T y)
    (G.edgeFinset.card = 91 → P ≤ 124 ∧ E ≤ 65) ∧
    (G.edgeFinset.card = 92 → P ≤ 129 ∧ E ≤ 73) := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  have cardT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have bSum := induced_degree_sum G T
  rw [edges] at bSum
  have xSum : (∑ y ∈ T, x y) = H := complementary_degree_sum G S ind
  have balance := core_edges_and_degrees G S ind
  rw [edges] at balance
  change H + 26 = G.edgeFinset.card at balance
  have regular (y : V) (hy : y ∈ T) :
      b y ≤ 4 ∧ b y ≤ x y ∧ b y+x y ≤ 9 ∧ 4 ≤ b y+x y := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26 + b y ≤ 26 + x y at sw
    have h := degreeOn_parts G S y
    change x y + b y = G.degree y at h
    have := cap y
    have := minimum y
    omega
  have clipped := core_clipped_sum G S tf ind bad
  rw [edges, size] at clipped
  change 26*11 + (∑ y ∈ T, x y*(b y+2-x y)) ≤ 11*26 + H at clipped
  have bound := moments26_of_degrees T cardT b x (by omega) regular bSum xSum (by omega)
  exact ⟨fun h => bound.1 (by omega), fun h => bound.2 (by omega)⟩

end N5Reduction
