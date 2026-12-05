import IndependentCoreNearFour
import IndependentCoreSevenPair

/-! Exclude the two largest remaining complementary edge counts at an independent side of size eleven. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem point_of_total {α : Type*} (U : Finset α) {f g : α → ℕ}
    (point : ∀ y ∈ U, f y ≤ g y) (sum : (∑ y ∈ U, f y) = ∑ y ∈ U, g y)
    {y : α} (hy : y ∈ U) : f y = g y := by
  by_contra ne
  exact (sum_lt_sum point ⟨y,hy,lt_of_le_of_ne (point y hy) ne⟩).ne sum

private theorem balanced_four_penalty (G : SimpleGraph V) (T I : Finset V)
    (size : T.card = 14) (cardI : I.card = 4) (sub : I ⊆ T)
    (ind : ∀ y ∈ I, ∀ z ∈ I, ¬ G.Adj y z) :
    let K := ∑ y ∈ I, degreeOn G T y
    let L := neighborhoodPenalty G T I
    (∃ q : ℕ, L+K = 2*q) ∧
      (L+K = 40 → K ≤ 20 → K = 20 ∧ ∀ y ∈ T, y ∉ I → degreeOn G I y = 2) ∧
      (L+K = 38 → K ≤ 19 → K = 19 ∧ NearBalancedFour G T I) := by
  let U := T \ I
  let d := degreeOn G I
  let K := ∑ y ∈ I, degreeOn G T y
  let L := neighborhoodPenalty G T I
  have sizeU : U.card = 10 := by rw [card_sdiff_of_subset sub, size, cardI]
  have dCap (y : V) : d y ≤ 4 := by
    have le : d y ≤ I.card := by
      change degreeOn G I y ≤ I.card
      rw [← coreProfile_card_eq_degreeOn]
      exact card_le_card (filter_subset ..)
    omega
  have zero {y : V} (hy : y ∈ I) : d y = 0 :=
    sum_eq_zero fun z hz => by simp [w, ind y hy z hz]
  have outside {y : V} (hy : y ∈ T) (hU : y ∉ U) : y ∈ I := by
    by_contra hn
    exact hU (mem_sdiff.mpr ⟨hy,hn⟩)
  have dx : (∑ y ∈ U, d y) = K := by
    change (∑ y ∈ U, d y) = ∑ y ∈ I, degreeOn G T y
    rw [degree_incidence_transpose G T I]
    exact sum_subset sdiff_subset (fun _ hy hU => zero (outside hy hU))
  have dl : (∑ y ∈ U, min (d y) (I.card-d y)) = L := by
    exact sum_subset sdiff_subset (fun y hy hU => by simp [zero (outside hy hU)])
  have point : ∀ q : Fin 5, min q.val (4-q.val)+q.val = 2*min q.val 2 := by
    decide +kernel
  have sum := sum_congr (s₁ := U) rfl fun y _ => point ⟨d y, by have := dCap y; omega⟩
  simp only [sum_add_distrib, ← mul_sum] at sum
  rw [← cardI, dl, dx] at sum
  have tight_degrees (k : ℕ) (hScore : L+K = 2*k) (hK : K ≤ k) :
      K = k ∧ ∀ y ∈ U, d y ≤ 2 := by
    have minUp := sum_le_sum (s := U) fun y _ => min_le_left (d y) 2
    rw [dx] at minUp
    have total : (∑ y ∈ U, min (d y) 2) = ∑ y ∈ U, d y := by
      rw [dx]
      omega
    constructor
    · omega
    · intro y hy
      have point := point_of_total U (fun y _ => min_le_left (d y) 2) total hy
      have up := min_le_right (d y) 2
      omega
  change (∃ q : ℕ, L+K = 2*q) ∧
    (L+K = 40 → K ≤ 20 → K = 20 ∧ ∀ y ∈ T, y ∉ I → degreeOn G I y = 2) ∧
    (L+K = 38 → K ≤ 19 → K = 19 ∧ NearBalancedFour G T I)
  refine ⟨⟨_,sum⟩, ?_, ?_⟩
  · intro tight kCap
    obtain ⟨exactK,each⟩ := tight_degrees 20 tight kCap
    refine ⟨exactK, ?_⟩
    have exactSum : (∑ y ∈ U, d y) = ∑ _y ∈ U, 2 := by
      simp only [dx, exactK, sum_const, nsmul_eq_mul, Nat.cast_id, sizeU]
      decide
    intro y hy hI
    exact point_of_total U each exactSum (mem_sdiff.mpr ⟨hy,hI⟩)
  · intro tight kCap
    obtain ⟨exactK,each⟩ := tight_degrees 19 tight kCap
    have deficit : (∑ y ∈ U, (2-d y)) = 1 := by
      have total := sum_congr (s₁ := U) rfl (fun y hy => Nat.sub_add_cancel (each y hy))
      simp only [sum_add_distrib, dx, exactK, sum_const, nsmul_eq_mul, Nat.cast_id, sizeU] at total
      omega
    have low (y : V) (hy : y ∈ U) : 1 ≤ d y := by
      have one : 2-d y ≤ ∑ z ∈ U, (2-d z) :=
        single_le_sum (f := fun z => 2-d z) (fun _ _ => Nat.zero_le _) hy
      omega
    let E := U.filter (fun y => d y = 1)
    have equal : E.card = 1 := by
      calc
        E.card = ∑ y ∈ U, (if d y = 1 then 1 else 0) := card_filter ..
        _ = ∑ y ∈ U, (2-d y) := by
          apply sum_congr rfl
          intro y hy
          have h₁ := low y hy
          have h₂ := each y hy
          split <;> omega
        _ = 1 := deficit
    refine ⟨exactK, ⟨cardI, sub, ind, ?_, ?_⟩⟩
    · intro y hy hI
      have hu : y ∈ U := mem_sdiff.mpr ⟨hy,hI⟩
      exact ⟨low y hu,each y hu⟩
    · intro y hy hI dy z hz hzI dz
      have yE : y ∈ E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hI⟩,dy⟩
      have zE : z ∈ E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz,hzI⟩,dz⟩
      exact card_le_one.mp (le_of_eq equal) y yE z zE

private theorem core_score_deficit : ∀ b g : Fin 10, b.val ≤ 8 → b.val+1 ≤ g.val →
    9*b.val+7*g.val+(7-b.val)*(9-g.val) = b.val*g.val+63 ∧
      9-g.val ≤ (7-b.val)*(9-g.val)+(if b.val = 7 ∧ g.val = 8 then 1 else 0) := by
  decide +kernel

private theorem profile_bound_large : ∀ h : Fin 10, 6 ≤ h.val →
    (14-h.val)*h.val+6 ≤ 5*h.val+24 ∧ (14-h.val)*h.val+12 ≤ 6*h.val+24 := by decide +kernel

theorem maximalSide_of_card_bound (G : SimpleGraph V) (S : Finset V) {k : ℕ}
    (size : S.card = k) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (bound : ∀ U : Finset V, (∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) → U.card ≤ k) :
    ∀ y ∈ Sᶜ, ∃ a ∈ S, G.Adj y a := by
  intro y hy
  by_contra! isolated
  have inner : ∀ a ∈ insert y S, ∀ b ∈ insert y S, ¬ G.Adj a b := by
    simp only [mem_insert]
    rintro a (rfl | ha) b (rfl | hb)
    · exact G.loopless.irrefl _
    · exact isolated b hb
    · exact fun adj => isolated a ha adj.symm
    · exact ind a ha b hb
  have large := bound (insert y S) inner
  rw [card_insert_of_notMem (mem_compl.mp hy), size] at large
  omega

private theorem independentCore_eleven_high_cases (G : SimpleGraph V) (S : Finset V) {e : ℕ}
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (maximalSide : ∀ y ∈ Sᶜ, ∃ a ∈ S, G.Adj y a)
    (eRange : e = 33 ∨ e = 34) (mLower : 89 ≤ G.edgeFinset.card)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = e) : False := by
  classical
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let I := coreProfile G T
  let h (a : V) := (I a).card
  let H := ∑ a ∈ S, h a
  let K (a : V) := ∑ y ∈ I a, b y
  let L (a : V) := neighborhoodPenalty G T (I a)
  let D := ∑ y ∈ T, b y*b y
  let tight (a : V) : Prop := h a = 4 ∧ L a+K a = 2*(e-14)
  let F := S.filter tight
  let s := if e = 33 then 6 else 5
  let d (y : V) := 9-G.degree y
  let q (y : V) := (7-b y)*d y
  let W := ∑ y ∈ T, q y
  let P := T.filter (fun y => b y = 7 ∧ G.degree y = 8)
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have hEq (a : V) (ha : a ∈ S) : h a = G.degree a :=
    card_coreProfile_compl G S ind ha
  have Hdegree : H = ∑ a ∈ S, G.degree a := sum_congr rfl hEq
  have Hsum : H+e = G.edgeFinset.card := by
    simpa only [← Hdegree, edges] using core_edges_and_degrees G S ind
  have bTotal : (∑ y ∈ T, b y) = 2*e := by
    have s := induced_degree_sum G T
    change (∑ y ∈ T, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at s
    simpa only [edges] using s
  have xTotal : (∑ y ∈ T, x y) = H := by
    rw [Hdegree]
    exact complementary_degree_sum G S ind
  have dTotal : (∑ y ∈ T, G.degree y) = H+2*e := by
    have totals := sum_congr (s₁ := T) rfl (fun y _ => (degreeOn_parts G S y).symm)
    change (∑ y ∈ T, G.degree y) = ∑ y ∈ T, (x y+b y) at totals
    simpa only [sum_add_distrib, xTotal, bTotal] using totals
  have cutLower := core_neighborhood_average G S tf ind bad
  change T.card*26+D ≤ T.card*(G.induce (Sᶜ : Finset V)).edgeFinset.card+∑ a ∈ S, L a at cutLower
  rw [sizeT, edges] at cutLower
  have Ksum := profile_weight_sum G S T b
  change (∑ a ∈ S, K a) = ∑ y ∈ T, x y*b y at Ksum
  have weight (y : V) (hy : y ∈ T) :
      9*b y+7*G.degree y+q y = x y*b y+b y*b y+63 ∧
        d y ≤ q y+(if b y = 7 ∧ G.degree y = 8 then 1 else 0) := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ e+x y at sw
    have le := cap y
    have parts := degreeOn_parts G S y
    change x y+b y = G.degree y at parts
    obtain ⟨a,ha,hadj⟩ := maximalSide y hy
    have cross : a ∈ coreProfile G S y := mem_filter.mpr ⟨ha,hadj⟩
    have xPos : 0 < x y := by
      change 0 < degreeOn G S y
      rw [← coreProfile_card_eq_degreeOn]
      exact card_pos.mpr ⟨a,cross⟩
    have bCap : b y ≤ 8 := by omega
    have gt : b y+1 ≤ G.degree y := by omega
    have bound := core_score_deficit ⟨b y, by omega⟩ ⟨G.degree y, by omega⟩ bCap gt
    obtain ⟨eq,lo⟩ := bound
    change 9*b y+7*G.degree y+q y = b y*G.degree y+63 at eq
    exact ⟨by simpa only [← parts, Nat.mul_add, mul_comm (b y) (x y)] using eq, lo⟩
  have lowerK := sum_congr (s₁ := T) rfl (fun y hy => (weight y hy).1)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT,
    bTotal, dTotal, ← Ksum] at lowerK
  change 9*(2*e)+7*(H+2*e)+W = (∑ a ∈ S, K a)+D+14*63 at lowerK
  have mixed (a : V) (ha : a ∈ S) : 2*K a+26 ≤ 8*h a+e := by
    have point (y : V) : 2*b y+2 ≤ 9+coreMixedGain G S y := by
      have part := degreeOn_parts G S y
      change x y+b y = G.degree y at part
      have gain : coreMixedGain G S y = b y+2-x y := rfl
      have := cap y
      omega
    have sum := sum_le_sum (s := I a) fun y _ => point y
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at sum
    change 2*K a+h a*2 ≤ h a*9+(∑ y ∈ I a, coreMixedGain G S y) at sum
    have bound := core_clipped_profile G S tf ind bad ha
    rw [edges, ← hEq a ha] at bound
    change 26+(∑ y ∈ I a, coreMixedGain G S y) ≤ e+h a at bound
    omega
  have sub (a : V) : I a ⊆ T := filter_subset ..
  have iInd (a : V) : ∀ y ∈ I a, ∀ z ∈ I a, ¬ G.Adj y z := coreProfile_independent G tf T a
  have intersect {a a' : V} (ha : a ∈ S) (ha' : a' ∈ S) (ne : a ≠ a') :
      (I a ∩ I a').Nonempty := by
    obtain ⟨y,hy,hy'⟩ := saturated a a' ne (ind a ha a' ha')
    have hT : y ∈ T := mem_compl.mpr fun hs => ind a ha y hs hy
    exact ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨hT,hy⟩,mem_filter.mpr ⟨hT,hy'⟩⟩⟩
  have unique : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ma a' ma'
    by_contra ne
    obtain ⟨ha,ta⟩ := mem_filter.mp ma
    obtain ⟨ha',ta'⟩ := mem_filter.mp ma'
    have haCard : (I a).card = 4 := ta.1
    have shared (y : V) (hy : y ∈ I a ∩ I a') : b y ≤ 7 := by
      obtain ⟨hy,hy'⟩ := mem_inter.mp hy
      have adj : G.Adj a y := (mem_filter.mp hy).2
      have adj' : G.Adj a' y := (mem_filter.mp hy').2
      have two : ({a,a'} : Finset V) ⊆ coreProfile G S y := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨ha,adj.symm⟩,mem_filter.mpr ⟨ha',adj'.symm⟩⟩
      have cnt := card_le_card two
      rw [card_insert_of_notMem (by simpa using ne), card_singleton, coreProfile_card_eq_degreeOn]
        at cnt
      change 2 ≤ x y at cnt
      have split := degreeOn_parts G S y
      change x y+b y = G.degree y at split
      have := cap y
      omega
    have same : I a = I a' ∧ K a = e-14 := by
      have eLo : 33 ≤ (G.induce (T : Set V)).edgeFinset.card := by
        change 33 ≤ (G.induce (Sᶜ : Finset V)).edgeFinset.card
        rw [edges]
        omega
      have tight_info (z : V) (hz : z ∈ S) (ht : tight z) :
          (e = 33 → K z = 19 ∧ NearBalancedFour G T (I z)) ∧
          (e = 34 → K z = 20 ∧ ∀ y ∈ T, y ∉ I z → degreeOn G (I z) y = 2) := by
        have hEq := ht.1
        have score := ht.2
        change L z+K z = 2*(e-14) at score
        have inc := mixed z hz
        rw [hEq] at inc
        have pen := balanced_four_penalty G T (I z) sizeT ht.1 (sub z) (iInd z)
        constructor
        · intro he
          have s38 : L z+K z = 38 := by omega
          have k19 : K z ≤ 19 := by omega
          exact pen.2.2 s38 k19
        · intro he
          have s40 : L z+K z = 40 := by omega
          have k20 : K z ≤ 20 := by omega
          exact pen.2.1 s40 k20
      rcases eRange with he|he
      · obtain ⟨ka,bal⟩ := (tight_info a ha ta).1 he
        obtain ⟨_,bal'⟩ := (tight_info a' ha' ta').1 he
        exact ⟨near_balanced_four_profiles_eq G T (I a) (I a') tf sizeT eLo bal bal'
          (intersect ha ha' ne), by omega⟩
      · obtain ⟨ka,bal⟩ := (tight_info a ha ta).2 he
        obtain ⟨_,bal'⟩ := (tight_info a' ha' ta').2 he
        exact ⟨balanced_four_profiles_eq G T (I a) (I a') tf sizeT (by omega) ta.1 ta'.1
          (sub a) (sub a') (iInd a) (iInd a') bal bal' (intersect ha ha' ne) shared, by omega⟩
    let p (z : V) := (commonRight G.Adj T (a,z)).card
    have pFour : p a' = 4 := by
      have eq : commonRight G.Adj T (a,a') = I a := by
        ext y
        constructor
        · intro hy
          have ⟨hy,hj,_⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hy,hj⟩
        · intro hy
          have hy' : y ∈ I a' := by rw [← same.1]; exact hy
          exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,(mem_filter.mp hy').2⟩
      exact (congrArg Finset.card eq).trans haCard
    have hmem : a' ∈ S.erase a := mem_erase.mpr ⟨Ne.symm ne,ha'⟩
    have correction : 4 ≤ ∑ z ∈ S.erase a, (2*p z-h z) := by
      have each := single_le_sum (f := fun z => 2*p z-h z) (fun _ _ => Nat.zero_le _) hmem
      rw [pFour, ta'.1] at each
      exact each
    have cut := coreProfile_cut_overlap G S tf ind bad ha
    change 26+K a+(∑ z ∈ S.erase a, (2*p z-h z)) ≤
      (G.induce (Sᶜ : Finset V)).edgeFinset.card+∑ z ∈ S.erase a, p z at cut
    rw [edges] at cut
    have total := coreProfile_overlap_row G S T ha
    change (∑ z ∈ S.erase a, p z)+h a = ∑ y ∈ I a, x y at total
    have hA := ta.1
    have limit (y : V) (hy : y ∈ I a) : x y+b y ≤ 9 := by
      exact (degreeOn_parts G S y).trans_le (cap y)
    have agg := sum_le_sum (s := I a) limit
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, haCard] at agg
    change (∑ y ∈ I a, x y)+K a ≤ 4*9 at agg
    omega
  have profile (a : V) (ha : a ∈ S) :
      L a+K a+6*(s-4) ≤ s*h a+24+2*(if tight a then 1 else 0) := by
    have hMin : 4 ≤ h a := (hEq a ha).symm ▸ minimum a
    have hMax : h a ≤ 9 := (hEq a ha).symm ▸ cap a
    have bounds := profile_penalty_upper G (sub a) (iInd a)
    change L a+K a ≤ (T.card-h a)*h a ∧ L a ≤ (T.card-h a)*(h a/2) at bounds
    rw [sizeT] at bounds
    by_cases hFour : h a = 4
    · have bound := mixed a ha
      have lCap : L a ≤ K a := by
        change neighborhoodPenalty G T (I a) ≤ ∑ y ∈ I a, degreeOn G T y
        rw [degree_incidence_transpose G T (I a)]
        exact sum_le_sum fun y _ => min_le_left ..
      have even := (balanced_four_penalty G T (I a) sizeT hFour (sub a) (iInd a)).1
      obtain ⟨q,even⟩ := even
      change L a+K a = 2*q at even
      rw [hFour] at bounds bound
      by_cases ht : tight a
      · rw [if_pos ht]
        have score := ht.2
        change L a+K a = 2*(e-14) at score
        rcases eRange with he|he <;> simp [s, he] <;> omega
      · have different : L a+K a ≠ 2*(e-14) := fun eq => ht ⟨hFour,eq⟩
        rw [if_neg ht]
        rcases eRange with he|he <;> simp [s, he] <;> omega
    · by_cases hFive : h a = 5
      · have bound := mixed a ha
        rw [hFive] at bound bounds
        rcases eRange with he|he <;> simp [s, he] <;> omega
      · have hBig : 6 ≤ h a := by omega
        have point := profile_bound_large ⟨h a, by omega⟩ hBig
        change (14-h a)*h a+6 ≤ 5*h a+24 ∧ (14-h a)*h a+12 ≤ 6*h a+24 at point
        rcases eRange with he|he <;> simp [s, he] <;> omega
  have upper := sum_le_sum (s := S) profile
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at upper
  have cnt : ∑ a ∈ S, (if tight a then 1 else 0) = F.card := (card_filter ..).symm
  rw [cnt] at upper
  change (∑ a ∈ S, L a)+(∑ a ∈ S, K a)+6*(11*(s-4)) ≤ s*H+11*24+2*F.card at upper
  rcases eRange with e33 | e34
  · simp [s,e33] at upper
    have two : 1 < P.card := by
      have deficitSum := sum_congr (s₁ := T) rfl fun y _ => Nat.sub_add_cancel (cap y)
      change (∑ y ∈ T, (d y+G.degree y)) = ∑ _y ∈ T, 9 at deficitSum
      simp only [sum_add_distrib, dTotal, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT] at deficitSum
      have near := sum_le_sum (s := T) fun y hy => (weight y hy).2
      simp only [sum_add_distrib] at near
      have pCard : (∑ y ∈ T, if b y = 7 ∧ G.degree y = 8 then (1 : ℕ) else 0) = P.card :=
        (card_filter ..).symm
      rw [pCard] at near
      change (∑ y ∈ T, d y) ≤ W+P.card at near
      omega
    obtain ⟨y,hy,z,hz,different⟩ := one_lt_card.mp two
    obtain ⟨hy,dy,gy⟩ : y ∈ T ∧ b y = 7 ∧ G.degree y = 8 := mem_filter.mp hy
    obtain ⟨hz,dz,gz⟩ : z ∈ T ∧ b z = 7 ∧ G.degree z = 8 := mem_filter.mp hz
    have pair : G.Adj y z := by
      by_contra no
      have free : ∀ u ∈ ({y,z} : Finset V), ∀ v ∈ ({y,z} : Finset V), ¬ G.Adj u v := by
        simp only [mem_insert, mem_singleton]
        rintro u (rfl | rfl) v (rfl | rfl)
        · exact G.loopless.irrefl _
        · exact no
        · exact fun adj => no adj.symm
        · exact G.loopless.irrefl _
      have inside : ({y,z} : Finset V) ⊆ Sᶜ := by
        intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hy
        · exact hz
      have sw := independentCore_switch_bound G S {y,z} ind free inside bad
      have ne : y ∉ ({z} : Finset V) := by simpa using different
      rw [sum_insert ne, sum_insert ne, sum_singleton, sum_singleton, edges, e33] at sw
      change 52+4*(b y+b z) ≤ 2*33+2*(G.degree y+G.degree z) at sw
      omega
    obtain ⟨a,ha,ay⟩ := maximalSide y hy
    obtain ⟨v,hv,vz⟩ := maximalSide z hz
    have cross : (∑ a ∈ S, G.degree a) ≤ 58 := by rw [← Hdegree]; omega
    exact core_adjacent_seven_impossible G S size tf ind minimum bad cross hy hz dy dz ha hv
      ay.symm vz.symm pair
  · simp [s,e34] at upper
    omega

theorem independentCore_eleven_no_34 (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (maximalSide : ∀ y ∈ Sᶜ, ∃ a ∈ S, G.Adj y a)
    (mLower : 89 ≤ G.edgeFinset.card)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 34) : False :=
  independentCore_eleven_high_cases G S size tf ind cap minimum bad saturated maximalSide
    (Or.inr rfl) mLower edges

theorem independentCore_eleven_no_33 (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (maximalSide : ∀ y ∈ Sᶜ, ∃ a ∈ S, G.Adj y a)
    (mLower : 89 ≤ G.edgeFinset.card)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 33) : False :=
  independentCore_eleven_high_cases G S size tf ind cap minimum bad saturated maximalSide
    (Or.inl rfl) mLower edges

end N5Reduction
