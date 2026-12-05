import IndependentCoreOverlap

/-! The equality case of the mixed-switch bound for a 27-edge core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private def tag (b x b₀ x₀ : ℕ) : ℕ := if b = b₀ ∧ x = x₀ then 1 else 0
private def five (b : ℕ) : ℕ := if b = 5 then 1 else 0

private theorem tight_point : ∀ b x : Fin 10,
    b.val ≤ x.val+1 → 4 ≤ b.val+x.val → b.val+x.val ≤ 9 →
    x.val*(b.val+2-x.val)+2*x.val+5 = 5*b.val →
    let u := tag b x 3 2
    let v := tag b x 3 5
    let w := tag b x 4 3
    let j := five b
    b.val+u+v = 4+j ∧
    x.val+3*u+2*w+j = 5 ∧
    x.val.choose 2 + 9*u+7*w+4*j = 10 ∧
    x.val*b.val+5*v = 2*x.val.choose 2+4*u+6*w+8*j ∧
    b.val+2-x.val+v = 1+2*(u+w+j) ∧
    x.val*v = 5*v := by decide +kernel

private theorem card_five_bound (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27) :
    ((Sᶜ : Finset V).filter (fun y => degreeOn G Sᶜ y = 5)).card ≤ 2 := by
  let F := (Sᶜ : Finset V).filter (fun y => degreeOn G Sᶜ y = 5)
  have pairwise : (↑F : Set V).Pairwise G.Adj := by
    intro u hu v hv different
    obtain ⟨hu, du⟩ := mem_filter.mp hu
    obtain ⟨hv, dv⟩ := mem_filter.mp hv
    by_contra hn
    have pair : ∀ a ∈ ({u,v} : Finset V), ∀ b ∈ ({u,v} : Finset V), ¬ G.Adj a b := by
      simp only [mem_insert, mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl)
      · exact G.loopless.irrefl _
      · exact hn
      · exact fun h => hn h.symm
      · exact G.loopless.irrefl _
    have inside : ({u,v} : Finset V) ⊆ Sᶜ := by simp [insert_subset_iff, hu, hv]
    have sw := independentCore_switch_bound G S {u,v} ind pair inside bad
    rw [sum_insert (by simpa using different), sum_insert (by simpa using different),
      sum_singleton, sum_singleton, edges, du, dv] at sw
    have := cap u
    have := cap v
    omega
  by_contra! large
  change 2 < F.card at large
  obtain ⟨R, subset, card⟩ := exists_subset_card_eq (show 3 ≤ F.card by omega)
  exact tf R ⟨pairwise.mono (show (↑R : Set V) ⊆ F from subset), card⟩

theorem core_27_card_five_bound (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27) :
    ((Sᶜ : Finset V).filter (fun y => degreeOn G Sᶜ y = 5)).card ≤ 2 :=
  card_five_bound G S tf ind cap bad edges

private theorem point_of_sum_eq {α : Type*} (T : Finset α) {f g : α → ℕ}
    (bounds : ∀ x ∈ T, f x ≤ g x) (total : (∑ x ∈ T, f x) = ∑ x ∈ T, g x)
    {x : α} (hx : x ∈ T) : f x = g x := by
  by_contra hn
  exact (sum_lt_sum bounds ⟨x,hx,lt_of_le_of_ne (bounds x hx) hn⟩).ne total

theorem independentCore_27_tight_moments (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27)
    (m : G.edgeFinset.card = 90) :
    let T := Sᶜ
    let b := degreeOn G T
    let x := degreeOn G S
    let P := ∑ y ∈ T, (x y).choose 2
    (P ≤ 116 ∧ (∑ y ∈ T, x y*b y) = 2*P+11) ∧
      ∀ a ∈ S, let I := coreProfile G T a
        4 ≤ I.card ∧ I.card ≤ 7 ∧ 5*I.card ≤ 5+∑ y ∈ I, x y := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let g := coreMixedGain G S
  let u (y : V) := tag (b y) (x y) 3 2
  let v (y : V) := tag (b y) (x y) 3 5
  let w (y : V) := tag (b y) (x y) 4 3
  let j (y : V) := five (b y)
  let U := ∑ y ∈ T, u y
  let W := ∑ y ∈ T, w y
  let J := ∑ y ∈ T, j y
  let R := ∑ y ∈ T, v y
  let P := ∑ y ∈ T, (x y).choose 2
  let K := ∑ y ∈ T, x y*b y
  let h (a : V) := (coreProfile G T a).card
  let H := ∑ a ∈ S, h a
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have hDegree : H = ∑ a ∈ S, G.degree a := sum_congr rfl fun a ha =>
    card_coreProfile_compl G S ind ha
  have Hsum : H = 63 := by
    have balance := core_edges_and_degrees G S ind
    rw [← hDegree, edges, m] at balance
    omega
  have xSum : (∑ y ∈ T, x y) = 63 := by
    have sum := complementary_degree_sum G S ind
    rw [← hDegree, Hsum] at sum
    exact sum
  have bSum : (∑ y ∈ T, b y) = 54 := by
    have sum := induced_degree_sum G T
    change (∑ y ∈ T, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at sum
    simpa only [edges] using sum
  have vertex (y : V) (hy : y ∈ T) : b y ≤ x y+1 ∧ 4 ≤ b y+x y ∧ b y+x y ≤ 9 := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ 27+x y at sw
    have balance := degreeOn_parts G S y
    change x y+b y = G.degree y at balance
    have := cap y
    have := minimum y
    omega
  have localBound (y : V) (hy : y ∈ T) : 5*b y ≤ x y*g y+2*x y+5 := by
    obtain ⟨h₁,_,h₂⟩ := vertex y hy
    have hb : b y ≤ 5 := by omega
    exact clipped27_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ hb h₁ h₂
  have tangents := sum_le_sum (s := T) localBound
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, xSum, bSum]
    at tangents
  have clipped := core_clipped_sum G S tf ind bad
  rw [edges, size, ← hDegree, Hsum] at clipped
  change 26*11 + (∑ y ∈ T, x y*g y) ≤ 11*27+63 at clipped
  have gainSum : (∑ y ∈ T, x y*g y) = 74 := by omega
  have total : (∑ y ∈ T, 5*b y) = ∑ y ∈ T, (x y*g y+2*x y+5) := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT,
      xSum, bSum, gainSum]
    decide
  have point (y : V) (hy : y ∈ T) :
      b y+u y+v y = 4+j y ∧
      x y+3*u y+2*w y+j y = 5 ∧
      (x y).choose 2+9*u y+7*w y+4*j y = 10 ∧
      x y*b y+5*v y = 2*(x y).choose 2+4*u y+6*w y+8*j y ∧
      g y+v y = 1+2*(u y+w y+j y) ∧ x y*v y = 5*v y := by
    obtain ⟨h₁,h₂,h₃⟩ := vertex y hy
    exact tight_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃
      (point_of_sum_eq T localBound total hy).symm
  have hLocal (a : V) (ha : a ∈ S) : (∑ y ∈ coreProfile G T a, g y) ≤ h a+1 := by
    have bound := core_clipped_profile G S tf ind bad ha
    rw [edges, ← card_coreProfile_compl G S ind ha] at bound
    change 26+(∑ y ∈ coreProfile G T a, g y) ≤ 27+h a at bound
    omega
  have hTotal : (∑ a ∈ S, ∑ y ∈ coreProfile G T a, g y) =
      ∑ a ∈ S, (h a+1) := by
    rw [profile_weight_sum]
    change (∑ y ∈ T, x y*g y) = _
    simp only [gainSum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, size]
    change 74 = H+11
    rw [Hsum]
  have profileShape (a : V) (ha : a ∈ S) :
      let I := coreProfile G T a
      1+(∑ y ∈ I, v y) = 2*((∑ y ∈ I, u y)+(∑ y ∈ I, w y)+(∑ y ∈ I, j y)) := by
    let I := coreProfile G T a
    have sub : I ⊆ T := filter_subset ..
    have sum := sum_congr (s₁ := I) rfl fun y hy => (point y (sub hy)).2.2.2.2.1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at sum
    have tight := point_of_sum_eq S hLocal hTotal ha
    change (∑ y ∈ I, g y) = I.card+1 at tight
    change (∑ y ∈ I, g y)+(∑ y ∈ I, v y) = I.card+
      2*((∑ y ∈ I, u y)+(∑ y ∈ I, w y)+(∑ y ∈ I, j y)) at sum
    change 1+(∑ y ∈ I, v y) = 2*((∑ y ∈ I, u y)+(∑ y ∈ I, w y)+(∑ y ∈ I, j y))
    omega
  have large : 3 ≤ R := by
    have one (a : V) (ha : a ∈ S) : 1 ≤ ∑ y ∈ coreProfile G T a, v y := by
      have shape := profileShape a ha
      change 1+(∑ y ∈ coreProfile G T a, v y) = _ at shape
      omega
    have sum := sum_le_sum (s := S) one
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, size, profile_weight_sum] at sum
    have weighted := sum_congr (s₁ := T) rfl fun y hy => (point y hy).2.2.2.2.2
    rw [← mul_sum] at weighted
    change (∑ y ∈ T, x y*v y) = 5*R at weighted
    change 11 ≤ ∑ y ∈ T, x y*v y at sum
    omega
  have jBound : J ≤ 2 := by
    have h := card_five_bound G S tf ind cap bad edges
    rw [card_filter] at h
    exact h
  have countsB := sum_congr (s₁ := T) rfl fun y hy => (point y hy).1
  have countsX := sum_congr (s₁ := T) rfl fun y hy => (point y hy).2.1
  have countsP := sum_congr (s₁ := T) rfl fun y hy => (point y hy).2.2.1
  have countsK := sum_congr (s₁ := T) rfl fun y hy => (point y hy).2.2.2.1
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, bSum, xSum]
    at countsB countsX countsP countsK
  change 54+U+R = 14*4+J at countsB
  change 63+3*U+2*W+J = 14*5 at countsX
  change P+9*U+7*W+4*J = 14*10 at countsP
  change K+5*R = 2*P+4*U+6*W+8*J at countsK
  have shapes : R = 3 ∧ U ≤ 1 ∧ P ≤ 116 ∧ K = 2*P+11 := by omega
  change (P ≤ 116 ∧ K = 2*P+11) ∧ _
  refine ⟨shapes.2.2, ?_⟩
  intro a ha
  let I := coreProfile G T a
  have sub : I ⊆ T := filter_subset ..
  have hmin : 4 ≤ I.card := by
    rw [card_coreProfile_compl G S ind ha]
    exact minimum a
  have inU : (∑ y ∈ I, u y) ≤ U := sum_le_sum_of_subset sub
  have inR : (∑ y ∈ I, v y) ≤ R := sum_le_sum_of_subset sub
  have eachB := sum_congr (s₁ := I) rfl fun y hy => (point y (sub hy)).1
  have eachX := sum_congr (s₁ := I) rfl fun y hy => (point y (sub hy)).2.1
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at eachB eachX
  have kloss := core_loss_of_independent_side G sub (coreProfile_independent G tf T a)
  change _ + 2*(∑ y ∈ I, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at kloss
  rw [edges] at kloss
  have shape := profileShape a ha
  change 1+(∑ y ∈ I, v y) = 2*((∑ y ∈ I, u y)+(∑ y ∈ I, w y)+(∑ y ∈ I, j y)) at shape
  change 4 ≤ I.card ∧ I.card ≤ 7 ∧ 5*I.card ≤ 5+∑ y ∈ I, x y
  exact ⟨hmin, by omega, by omega⟩

end N5Reduction
