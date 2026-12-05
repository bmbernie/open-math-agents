import IndependentCoreClipped
import IndependentCoreRectangles

/-! A weighted neighborhood-cut bound for an independent side of size eleven. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

noncomputable def neighborhoodPenalty (G : SimpleGraph V) (T I : Finset V) : ℕ :=
  ∑ r ∈ T, min (degreeOn G I r) (I.card-degreeOn G I r)

theorem degree_incidence_transpose (G : SimpleGraph V) (T I : Finset V) :
    (∑ y ∈ I, degreeOn G T y) = ∑ r ∈ T, degreeOn G I r := by
  unfold degreeOn
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by simp only [w, G.adj_comm y r]

theorem core_neighborhood_average (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let T := Sᶜ
    let b := degreeOn G T
    T.card*26 + (∑ y ∈ T, b y*b y) ≤
      T.card*(G.induce (T : Set V)).edgeFinset.card +
      ∑ a ∈ S, neighborhoodPenalty G T (coreProfile G T a) := by
  classical
  let T := Sᶜ
  let b := degreeOn G T
  let e := (G.induce (T : Set V)).edgeFinset.card
  let I := coreProfile G T
  let h (a : V) := (I a).card
  let term (r a : V) := min (degreeOn G (I a) r) (h a-degreeOn G (I a) r)
  have each (r : V) : 26+(∑ y ∈ I r, b y) ≤ e+∑ a ∈ S, term r a := by
    let c : Col := fun y => if y ∈ I r then 0 else 1
    have sub : I r ⊆ T := filter_subset ..
    have core := core_loss_of_independent_side G sub (coreProfile_independent G tf T r)
    change loss G c T+2*(∑ y ∈ I r, b y) = 2*e at core
    have extension := coreProfile_loss G S ind bad c
    change 52 ≤ loss G c T + 2*∑ a ∈ S, min
      (((I a).filter (fun y => c y = 0)).card) (((I a).filter (fun y => c y = 1)).card) at extension
    have left (a : V) : ((I a).filter (fun y => c y = 0)).card = degreeOn G (I a) r := by
      rw [← coreProfile_card_eq_degreeOn]
      apply congrArg Finset.card
      ext y
      simp [c, I, coreProfile, and_assoc]
      tauto
    have right (a : V) : ((I a).filter (fun y => c y = 1)).card = h a-degreeOn G (I a) r := by
      have partition := card_filter_add_card_filter_not (s := I a) (p := fun y => c y = 0)
      rw [left] at partition
      have neg : ((I a).filter (fun y => c y = 1)) = (I a).filter (fun y => c y ≠ 0) := by
        ext y
        by_cases hy : y ∈ I r <;> simp [c, hy]
      rw [neg]
      exact Nat.eq_sub_of_add_eq (by simpa only [add_comm] using partition)
    simp_rw [left, right] at extension
    change 52 ≤ loss G c T + 2*∑ a ∈ S, term r a at extension
    omega
  have aggregate := sum_le_sum (s := T) fun r _ => each r
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at aggregate
  change T.card*26+(∑ r ∈ T, ∑ y ∈ coreProfile G T r, b y) ≤
    T.card*e+∑ r ∈ T, ∑ a ∈ S, term r a at aggregate
  rw [profile_weight_sum G T T b] at aggregate
  rw [sum_comm (s := T) (t := S)] at aggregate
  exact aggregate

theorem profile_penalty_upper (G : SimpleGraph V) {T I : Finset V} (sub : I ⊆ T)
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    let L := neighborhoodPenalty G T I
    let K := ∑ y ∈ I, degreeOn G T y
    L+K ≤ (T.card-I.card)*I.card ∧
      L ≤ (T.card-I.card)*(I.card/2) := by
  classical
  let U := T \ I
  let x := degreeOn G I
  let g (y : V) := min (x y) (I.card-x y)
  have outside {y : V} (hy : y ∈ T) (hU : y ∉ U) : y ∈ I := by
    by_contra hn
    exact hU (mem_sdiff.mpr ⟨hy, hn⟩)
  have zero {y : V} (hy : y ∈ I) : x y = 0 :=
    sum_eq_zero fun z hz => by simp [w, ind y hy z hz]
  have uSub : U ⊆ T := sdiff_subset
  have sumX : (∑ y ∈ U, x y) = ∑ y ∈ T, x y := by
    exact sum_subset uSub (fun _ hy hnot => zero (outside hy hnot))
  have sumG : (∑ y ∈ U, g y) = neighborhoodPenalty G T I := by
    exact sum_subset uSub (fun y hy hnot => by simp [g, zero (outside hy hnot)])
  have count : U.card = T.card-I.card := card_sdiff_of_subset sub
  have xCap (y : V) : x y ≤ I.card := by
    change degreeOn G I y ≤ I.card
    rw [← coreProfile_card_eq_degreeOn]
    exact card_le_card (filter_subset ..)
  have first (y : V) : g y+x y ≤ I.card := by
    have m := min_le_right (x y) (I.card-x y)
    have := xCap y
    dsimp only [g]
    omega
  have second (y : V) : g y ≤ I.card/2 := by
    have h₁ := min_le_left (x y) (I.card-x y)
    have h₂ := min_le_right (x y) (I.card-x y)
    have := xCap y
    dsimp only [g]
    omega
  have f := sum_le_sum (s := U) fun y _ => first y
  have s := sum_le_sum (s := U) fun y _ => second y
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, sumG, sumX, count] at f s
  rw [← degree_incidence_transpose G T I] at f
  exact ⟨f,s⟩

private def oddPenalty (e h : ℕ) : ℕ := if e ≤ 35 ∧ h%2 = 1 then 2 else 0

private theorem profile_tangent_point : ∀ h : Fin 10, 4 ≤ h.val → h.val ≠ 5 →
    (14-h.val)*h.val + (if h.val%2 = 1 then 2 else 0) ≤ 4*h.val+24 := by
  decide +kernel

private theorem weighted_degree_point : ∀ b g : Fin 10,
    9*b.val+9*g.val ≤ b.val*g.val+81 := by decide +kernel

theorem independentCore_eleven_high_bound (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (mLower : 89 ≤ G.edgeFinset.card) :
    let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
    5*G.edgeFinset.card+17*e ≤ 1034 ∧
      (G.edgeFinset.card = 91 → e ≤ 33) := by
  classical
  let T := Sᶜ
  let e := (G.induce (T : Set V)).edgeFinset.card
  let b := degreeOn G T
  let x := degreeOn G S
  let I := coreProfile G T
  let h (a : V) := (I a).card
  let H := ∑ a ∈ S, h a
  let K (a : V) := ∑ y ∈ I a, b y
  let L (a : V) := neighborhoodPenalty G T (I a)
  let D := ∑ y ∈ T, b y*b y
  let M := ∑ a ∈ S, oddPenalty e (h a)
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have bTotal : (∑ y ∈ T, b y) = 2*e := induced_degree_sum G T
  have hEq (a : V) (ha : a ∈ S) : h a = G.degree a :=
    card_coreProfile_compl G S ind ha
  have Hdegree : H = ∑ a ∈ S, G.degree a := sum_congr rfl hEq
  have Hsum : H+e = G.edgeFinset.card := by
    simpa only [← Hdegree] using core_edges_and_degrees G S ind
  have xTotal : (∑ y ∈ T, x y) = H := by
    rw [Hdegree]
    exact complementary_degree_sum G S ind
  have dTotal : (∑ y ∈ T, G.degree y) = H+2*e := by
    have totals := sum_congr (s₁ := T) rfl (fun y _ => (degreeOn_parts G S y).symm)
    change (∑ y ∈ T, G.degree y) = ∑ y ∈ T, (x y+b y) at totals
    simp only [sum_add_distrib, xTotal, bTotal] at totals
    exact totals
  have eCap : e ≤ 37 := by
    have total := sum_le_sum (s := T) fun y _ => cap y
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, dTotal] at total
    omega
  have cutLower := core_neighborhood_average G S tf ind bad
  change T.card*26+D ≤ T.card*e+∑ a ∈ S, L a at cutLower
  rw [sizeT] at cutLower
  have Ksum := profile_weight_sum G S T b
  change (∑ a ∈ S, K a) = ∑ y ∈ T, x y*b y at Ksum
  have weight (y : V) (hy : y ∈ T) :
      9*b y+9*G.degree y ≤ x y*b y+b y*b y+81 := by
    have le := cap y
    have parts := degreeOn_parts G S y
    change x y+b y = G.degree y at parts
    have bCap : b y ≤ 9 := by omega
    have bound := weighted_degree_point ⟨b y, by omega⟩ ⟨G.degree y, by omega⟩
    change 9*b y+9*G.degree y ≤ b y*G.degree y+81 at bound
    simpa only [← parts, Nat.mul_add, mul_comm (b y) (x y)] using bound
  have lowerK := sum_le_sum (s := T) weight
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT,
    bTotal, dTotal, ← Ksum] at lowerK
  change 9*(2*e)+9*(H+2*e) ≤ (∑ a ∈ S, K a)+D+14*81 at lowerK
  have mixed (a : V) (ha : a ∈ S) : 2*K a+26 ≤ 8*h a+e := by
    have point (y : V) : 2*b y+2 ≤ 9+coreMixedGain G S y := by
      have part := degreeOn_parts G S y
      change x y+b y = G.degree y at part
      have gain : coreMixedGain G S y = b y+2-x y := rfl
      have := cap y
      omega
    have total := sum_le_sum (s := I a) fun y _ => point y
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at total
    change 2*K a+h a*2 ≤ h a*9+(∑ y ∈ I a, coreMixedGain G S y) at total
    have cut := core_clipped_profile G S tf ind bad ha
    change 26+(∑ y ∈ I a, coreMixedGain G S y) ≤ e+G.degree a at cut
    rw [← hEq a ha] at cut
    omega
  have profile (a : V) (ha : a ∈ S) : L a+K a+oddPenalty e (h a) ≤ 4*h a+24 := by
    have hMin : 4 ≤ h a := (hEq a ha).symm ▸ minimum a
    have hMax : h a ≤ 9 := (hEq a ha).symm ▸ cap a
    have sub : I a ⊆ T := filter_subset ..
    have bounds := profile_penalty_upper G sub (coreProfile_independent G tf T a)
    change L a+K a ≤ (T.card-h a)*h a ∧ L a ≤ (T.card-h a)*(h a/2) at bounds
    rw [sizeT] at bounds
    by_cases hFive : h a = 5
    · have cut := mixed a ha
      rw [hFive] at cut bounds ⊢
      by_cases he : e ≤ 35 <;> simp [oddPenalty, he] <;> omega
    · have tv := profile_tangent_point ⟨h a, by omega⟩ hMin hFive
      change (14-h a)*h a+(if h a%2 = 1 then 2 else 0) ≤ 4*h a+24 at tv
      have bump : oddPenalty e (h a) ≤ (if h a%2 = 1 then 2 else 0) := by
        by_cases he : e ≤ 35 <;> simp [oddPenalty, he]
      omega
  have upper := sum_le_sum (s := S) profile
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at upper
  change (∑ a ∈ S, L a)+(∑ a ∈ S, K a)+M ≤ 4*H+11*24 at upper
  have combined : 5*G.edgeFinset.card+17*e+M ≤ 1034 := by omega
  change 5*G.edgeFinset.card+17*e ≤ 1034 ∧ (G.edgeFinset.card = 91 → e ≤ 33)
  refine ⟨by omega, ?_⟩
  intro m
  by_contra! high
  have e34 : e = 34 := by omega
  have odd : ∃ a ∈ S, h a%2 = 1 := by
    by_contra! none
    have s := sum_congr (s₁ := S) rfl fun a ha =>
      show h a = 2*(h a/2) by have := none a ha; omega
    rw [← mul_sum] at s
    change H = 2*∑ a ∈ S, h a/2 at s
    omega
  obtain ⟨a,ha,odd⟩ := odd
  have one : 2 ≤ M := by
    have lo := single_le_sum (f := fun a => oddPenalty e (h a)) (fun _ _ => Nat.zero_le _) ha
    simpa [M, oddPenalty, e34, odd] using lo
  omega

end N5Reduction
