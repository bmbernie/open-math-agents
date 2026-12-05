import IndependentCore28BaseDual

/-! Realize the uncolored overlap model of a histogram by a graph. -/

namespace N5Reduction.Core28Histograms

open Finset SimpleGraph
open scoped Classical

private theorem profile_weight_sum_int (G : SimpleGraph V) (S T : Finset V) (f : V → ℤ) :
    (∑ a ∈ S, ∑ y ∈ coreProfile G T a, f y) = ∑ y ∈ T, (degreeOn G S y : ℤ)*f y := by
  simp_rw [coreProfile, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by
    rw [degreeOn, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun a _ => by by_cases hadj : G.Adj a y <;> simp [w,G.adj_comm y a,hadj]

private theorem profile_erase_count (S : Finset V) (h : V → TypeCode) {a : V} (ha : a ∈ S)
    (j : TypeCode) : ((S.erase a).filter (fun y => h y = j)).card =
      (S.filter (fun y => h y = j)).card - (if h a = j then 1 else 0) := by
  have eq : (S.erase a).filter (fun y => h y = j) = (S.filter (fun y => h y = j)).erase a := by
    ext y
    simp only [mem_filter, mem_erase]
    tauto
  rw [eq]
  by_cases hz : h a = j
  · rw [if_pos hz, card_erase_of_mem (mem_filter.mpr ⟨ha,hz⟩)]
  · rw [if_neg hz, Nat.sub_zero, erase_eq_of_notMem]
    exact fun hy => hz (mem_filter.mp hy).2

set_option maxHeartbeats 1000000 in
theorem BaseDual.graph_upper (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    (d : BaseDual) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    let q (a : V) := histogram coreTypes (coreProfile G T a) c
    let B := histogram coreTypes T c
    let A := histogram profileTypes S h
    2*(∑ a ∈ S, profileCoefficient d A (q a))+
      (∑ ab ∈ S.offDiag, pairCoefficient d (q ab.1) (q ab.2) (commonRight G.Adj T ab).card) ≤
      2*dualBound d B A := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let I := coreProfile G T
  let c (y : V) := (b y,x y)
  let h (a : V) := (0,(I a).card)
  let q (a : V) := histogram coreTypes (I a) c
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let D := ∑ y ∈ T, b y*b y
  let H₂ := ∑ a ∈ S, (h a).2*((h a).2-1)
  change 2*(∑ a ∈ S, profileCoefficient d A (q a))+
    (∑ ab ∈ S.offDiag, pairCoefficient d (q ab.1) (q ab.2) (p ab)) ≤ 2*dualBound d B A
  have types := core_28_type_parameters G S size tf ind cap minimum bad saturated edges
  have covers (y : V) (hy : y ∈ T) : c y ∈ coreTypes := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := types.1 y hy
    change 1 ≤ b y at h₁
    change b y ≤ 5 at h₂
    change 1 ≤ x y at h₃
    change b y ≤ x y+2 at h₄
    change 4 ≤ b y+x y at h₅
    change b y+x y ≤ 9 at h₆
    exact coreTypes_complete ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄ h₅ h₆
  have support (a : V) (ha : a ∈ S) : h a ∈ profileTypes := by
    obtain ⟨lo,hi⟩ := types.2.2.2.2.2 a ha
    change 4 ≤ (h a).2 at lo
    change (h a).2 ≤ 8 at hi
    exact profileTypes_complete ⟨(h a).2, by omega⟩ lo
  have sub (a : V) : I a ⊆ T := filter_subset ..
  have cq (a : V) : (q a).sum = (h a).2 :=
    histogram_total coreTypes (I a) c coreTypes_nodup (fun y hy => covers y (sub a hy))
  have kEq (a : V) : profileDegree (q a) = ∑ y ∈ I a, b y :=
    weight_histogram coreTypes (I a) c coreTypes_nodup (fun y hy => covers y (sub a hy)) _
  have D_eq : weight (fun t => t.1*t.1) coreTypes B = D :=
    weight_histogram coreTypes T c coreTypes_nodup covers _
  have H_eq : weight (fun t => t.2*(t.2-1)) profileTypes A = H₂ :=
    weight_histogram profileTypes S h profileTypes_nodup support _
  have sizes : (∑ a ∈ S, d.sizes (q a).sum) = sizeTerm d A := by
    simp_rw [cq]
    exact (histogram_rowSum_weight (fun t => d.sizes t.2) profileTypes S h profileTypes_nodup support).symm
  have incidence : (∑ a ∈ S, incidenceTerm d (q a)) = incidenceBound d B := by
    have rows (a : V) : incidenceTerm d (q a) = ∑ y ∈ I a, d.incidences (c y) :=
      histogram_rowSum_weight d.incidences coreTypes (I a) c coreTypes_nodup
        (fun y hy => covers y (sub a hy))
    simp_rw [rows]
    rw [profile_weight_sum_int G S T]
    unfold incidenceBound
    change (∑ y ∈ T, (x y : ℤ)*d.incidences (c y)) =
      rowSum (fun t n => (n*t.2 : ℕ)*d.incidences t) coreTypes (histogram coreTypes T c)
    simp only [Nat.cast_mul,mul_assoc]
    exact (histogram_rowSum_weight (fun t => (t.2 : ℤ)*d.incidences t) coreTypes T c
      coreTypes_nodup covers).symm
  have pairCounts (a : V) (ha : a ∈ S) :
      (∑ z ∈ S.erase a, d.pairCounts (q a) (q z).sum) = pairCountTerm d A (q a) := by
    simp_rw [cq]
    have er := histogram_rowSum_weight (fun t => d.pairCounts (q a) t.2) profileTypes (S.erase a) h
      profileTypes_nodup (fun y hy => support y (mem_erase.mp hy).2)
    rw [histogram_rowSum _ _ _ _ profileTypes_nodup] at er
    rw [← er]
    unfold pairCountTerm
    change _ = rowSum _ profileTypes (histogram profileTypes S h)
    rw [histogram_rowSum _ _ _ _ profileTypes_nodup]
    apply sum_congr rfl
    intro j hj
    rw [profile_erase_count S h ha]
    have j0 : j.1 = 0 := by
      have hj' : j ∈ profileTypes := by simpa using hj
      simp [profileTypes] at hj'
      rcases hj' with rfl | rfl | rfl | rfl | rfl <;> rfl
    have eq : (h a = j) ↔ (j.2 = (q a).sum) := by
      exact ⟨fun h' => (congrArg Prod.snd h').symm.trans (cq a).symm,
        fun h' => Prod.ext j0.symm ((cq a).symm.trans h'.symm)⟩
    simp only [eq]
  have moments (a : V) (ha : a ∈ S) :
      (∑ z ∈ S.erase a, p (a,z)) = profileMoment (q a) := by
    have row := coreProfile_overlap_row G S T ha
    change (∑ z ∈ S.erase a, p (a,z))+(I a).card = ∑ y ∈ I a, x y at row
    have telescope (y : V) (hy : y ∈ I a) : x y-1+1 = x y :=
      Nat.sub_add_cancel (types.1 y (sub a hy)).2.2.1
    have total := sum_congr (s₁ := I a) rfl telescope
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at total
    change (∑ y ∈ I a, (x y-1))+(I a).card = ∑ y ∈ I a, x y at total
    have weightEq : profileMoment (q a) = ∑ y ∈ I a, (x y-1) :=
      weight_histogram coreTypes (I a) c coreTypes_nodup (fun y hy => covers y (sub a hy)) _
    omega
  have cuts (a : V) (ha : a ∈ S) :
      (((∑ z ∈ S.erase a, (2*p (a,z)-(q z).sum)) : ℕ) : ℤ) ≤ profileSlack (q a) := by
    simp_rw [cq]
    have bound := coreProfile_cut_overlap G S tf ind bad ha
    change 26+ (∑ y ∈ I a, b y) + (∑ z ∈ S.erase a, (2*p (a,z)-(h z).2)) ≤
      (G.induce (Sᶜ : Finset V)).edgeFinset.card+∑ z ∈ S.erase a, p (a,z) at bound
    rw [edges,moments a ha,← kEq a] at bound
    have slackEq : profileSlack (q a) = 2+(profileMoment (q a) : ℤ)-profileDegree (q a) := by
      unfold profileSlack
      change 2+rowSum _ coreTypes (histogram coreTypes (I a) c) = _
      rw [histogram_rowSum_weight _ _ _ _ coreTypes_nodup (fun y hy => covers y (sub a hy))]
      have point (y : V) (hy : y ∈ I a) :
          ((c y).2 : ℤ)-(c y).1-1 = ((x y-1 : ℕ) : ℤ)-b y := by
        have xpos : 1 ≤ x y := (types.1 y (sub a hy)).2.2.1
        change (x y : ℤ)-b y-1 = ((x y-1 : ℕ) : ℤ)-b y
        rw [Nat.cast_sub xpos]
        ring
      rw [sum_congr rfl point, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← kEq a]
      have equal : profileMoment (q a) = ∑ y ∈ I a, (x y-1) :=
        weight_histogram coreTypes (I a) c coreTypes_nodup (fun y hy => covers y (sub a hy)) _
      rw [← equal]
      ring
    rw [slackEq]
    have signed : (((∑ z ∈ S.erase a, (2*p (a,z)-(h z).2)) : ℕ) : ℤ) + profileDegree (q a) ≤
        2+profileMoment (q a) := by
      exact_mod_cast (show (∑ z ∈ S.erase a, (2*p (a,z)-(h z).2)) + profileDegree (q a) ≤
        2+profileMoment (q a) by omega)
    omega
  have sym (ab : V × V) : p ab.swap = p ab := by
    change (commonRight G.Adj T ab.swap).card = (commonRight G.Adj T ab).card
    apply congrArg Finset.card
    ext y
    simp [commonRight,and_comm]
  have rectangle :
      2*((weight (fun t => t.2*(t.2-1)) profileTypes A : ℕ)-189 : ℤ) ≤
        ((∑ ab ∈ S.offDiag, (p ab).choose 2) : ℕ) := by
    rw [H_eq]
    let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
    have bound := (coreOverlap_bounds G S (le_of_eq size) tf ind cap bad).2.2
    change 4*H₂+12*(G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ Q+6*T.offDiag.card at bound
    have sizeT : T.card = 14 := by
      rw [show T = Sᶜ from rfl, card_compl, size]
      decide
    rw [edges,offDiag_card,sizeT] at bound
    have each (ab : V × V) (hab : ab ∈ S.offDiag) : p ab*(p ab-1) = 2*(p ab).choose 2 := by
      have ha := (mem_offDiag.mp hab).1
      have cap := (types.2.2.2.2.2 ab.1 ha).2
      have contain : commonRight G.Adj T ab ⊆ I ab.1 := fun y hy =>
        mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
      have num := card_le_card contain
      change p ab ≤ (I ab.1).card at num
      change (I ab.1).card ≤ 8 at cap
      have point : ∀ n : Fin 9, n.val*(n.val-1) = 2*n.val.choose 2 := by decide +kernel
      exact point ⟨p ab,by omega⟩
    have sum := sum_congr (s₁ := S.offDiag) rfl each
    rw [← mul_sum] at sum
    change Q = 2*(∑ ab ∈ S.offDiag, (p ab).choose 2) at sum
    omega
  have average : ((weight (fun t => t.1*t.1) coreTypes B : ℕ) : ℤ)-28 ≤
      ((∑ a ∈ S, profilePenaltyCap (q a)) : ℕ) := by
    rw [D_eq]
    have lower := core_neighborhood_average G S tf ind bad
    change T.card*26+D ≤ T.card*(G.induce (Sᶜ : Finset V)).edgeFinset.card +
      ∑ a ∈ S, neighborhoodPenalty G T (I a) at lower
    have sizeT : T.card = 14 := by
      rw [show T = Sᶜ from rfl, card_compl, size]
      decide
    rw [edges,sizeT] at lower
    have each (a : V) (ha : a ∈ S) : neighborhoodPenalty G T (I a) ≤ profilePenaltyCap (q a) := by
      have free := coreProfile_independent G tf T a
      have bounds := profile_penalty_upper G (sub a) free
      rw [← kEq a, sizeT] at bounds
      have inc : neighborhoodPenalty G T (I a) ≤ profileDegree (q a) := by
        rw [kEq a,degree_incidence_transpose G T (I a)]
        exact sum_le_sum fun y _ => min_le_left ..
      have hSize : (q a).sum = (I a).card := cq a
      obtain ⟨h₁,h₂⟩ := bounds
      have area : neighborhoodPenalty G T (I a) ≤ (I a).card*(14-(I a).card)-profileDegree (q a) := by
        rw [Nat.mul_comm (I a).card]
        omega
      have half : neighborhoodPenalty G T (I a) ≤ (I a).card/2*(14-(I a).card) := by
        rw [Nat.mul_comm]
        exact h₂
      unfold profilePenaltyCap
      rw [hSize]
      exact le_min inc (le_min area half)
    have upper := sum_le_sum each
    omega
  rw [Nat.cast_sum] at rectangle average
  exact d.model_upper S B A q p sym sizes incidence pairCounts moments cuts rectangle average

theorem BaseDual.eliminates_graph (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    (d : BaseDual) (offset : ℤ) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    let q (a : V) := histogram coreTypes (coreProfile G T a) c
    let B := histogram coreTypes T c
    let A := histogram profileTypes S h
    (∀ a ∈ S, 0 ≤ profileCoefficient d A (q a)+offset) →
    (∀ ab ∈ S.offDiag, 0 ≤ pairCoefficient d (q ab.1) (q ab.2) (commonRight G.Adj T ab).card+offset) →
    dualBound d B A+66*offset < 0 → False := by
  let T := Sᶜ
  let c (y : V) := (degreeOn G T y,degreeOn G S y)
  let h (a : V) := (0,(coreProfile G T a).card)
  let q (a : V) := histogram coreTypes (coreProfile G T a) c
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  change (∀ a ∈ S, 0 ≤ profileCoefficient d A (q a)+offset) →
    (∀ ab ∈ S.offDiag, 0 ≤ pairCoefficient d (q ab.1) (q ab.2) (p ab)+offset) →
    dualBound d B A+66*offset < 0 → False
  intro profileSign pairSign negative
  have upper : 2*(∑ a ∈ S, profileCoefficient d A (q a))+
    (∑ ab ∈ S.offDiag, pairCoefficient d (q ab.1) (q ab.2) (p ab)) ≤ 2*dualBound d B A :=
    d.graph_upper G S size tf ind cap minimum bad saturated edges
  have profilesLower := sum_le_sum (s := S) profileSign
  have pairsLower := sum_le_sum (s := S.offDiag) pairSign
  simp only [sum_const_zero, sum_add_distrib, sum_const, nsmul_eq_mul, size, offDiag_card]
    at profilesLower pairsLower
  norm_num at profilesLower pairsLower
  omega

end N5Reduction.Core28Histograms
