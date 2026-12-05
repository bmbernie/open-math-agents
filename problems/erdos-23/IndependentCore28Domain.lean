import IndependentCore28BaseGraph

/-! The finite compositions and overlaps used by the count certificates. -/

namespace N5Reduction.Core28Histograms

open Finset SimpleGraph
open scoped Classical

def subcounts : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | m::ms, budget =>
    (List.range (min m budget+1)).flatMap fun n => (subcounts ms (budget-n)).map (n::·)

theorem subcounts_complete {ns ms : List ℕ} (le : List.Forall₂ (· ≤ ·) ns ms)
    {budget : ℕ} (sum : ns.sum ≤ budget) : ns ∈ subcounts ms budget := by
  induction le generalizing budget with
  | nil => simp [subcounts]
  | @cons n m ns ms h hns ih =>
    simp only [List.sum_cons] at sum
    simp only [subcounts, List.mem_flatMap, List.mem_range]
    have h₀ : n < min m budget+1 := by have := le_min h (show n ≤ budget by omega); omega
    exact ⟨n,h₀,List.mem_map.mpr ⟨ns,ih (by omega),rfl⟩⟩

def profileSizeCount (profiles : List ℕ) (h : ℕ) : ℕ :=
  weight (fun t => if t.2 = h then 1 else 0) profileTypes profiles

def profileGain (p : List ℕ) : ℕ :=
  weight (fun t => t.1+2-t.2) coreTypes p

def allowsProfile (profiles p : List ℕ) : Bool :=
  let h := p.sum
  let K := profileDegree p
  decide (4 ≤ h ∧ h ≤ 8 ∧ 0 < profileSizeCount profiles h ∧
    max (28-(14-h)^2/4) (14-h) ≤ K ∧ K ≤ 28 ∧
    2*K ≤ 8*h+2 ∧ profileGain p ≤ h+2 ∧ 0 ≤ profileSlack p ∧ weight five coreTypes p ≤ 2)

def possibleProfiles (core profiles : List ℕ) : List (List ℕ) :=
  (subcounts core 8).filter (allowsProfile profiles)

private theorem hist_mono (ts : List TypeCode) (code : V → TypeCode)
    {I T : Finset V} (sub : I ⊆ T) :
    List.Forall₂ (· ≤ ·) (histogram ts I code) (histogram ts T code) := by
  induction ts with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    exact List.Forall₂.cons (card_le_card (filter_subset_filter _ sub)) ih

theorem actual_mem_possibleProfiles (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) {a : V} (ha : a ∈ S) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (v : V) := (0,(coreProfile G T v).card)
    histogram coreTypes (coreProfile G T a) c ∈
      possibleProfiles (histogram coreTypes T c) (histogram profileTypes S h) := by
  let T := Sᶜ
  let I := coreProfile G T a
  let b := degreeOn G T
  let x := degreeOn G S
  let c (y : V) := (b y,x y)
  let h (v : V) := (0,(coreProfile G T v).card)
  let q := histogram coreTypes I c
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  have sub : I ⊆ T := filter_subset ..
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
  have profileCover (v : V) (hv : v ∈ S) : h v ∈ profileTypes := by
    obtain ⟨lo,hi⟩ := types.2.2.2.2.2 v hv
    change 4 ≤ (h v).2 at lo
    change (h v).2 ≤ 8 at hi
    exact profileTypes_complete ⟨(h v).2,by omega⟩ lo
  have qCard : q.sum = I.card :=
    histogram_total coreTypes I c coreTypes_nodup (fun y hy => covers y (sub hy))
  have point := profile_28_admissible G S size tf ind cap minimum bad saturated edges ha
  change 4 ≤ I.card ∧ I.card ≤ 8 ∧
    14-I.card ≤ (∑ y ∈ I, b y) ∧ (∑ y ∈ I, b y) ≤ 28 ∧
    4*(28-(∑ y ∈ I, b y)) ≤ (14-I.card)^2 ∧
    2*(∑ y ∈ I, b y) ≤ 8*I.card+2 ∧
    (∑ y ∈ I, coreMixedGain G S y) ≤ I.card+2 ∧
    (I.filter (fun y => b y = 5)).card ≤ 2 at point
  obtain ⟨hlo,hhi,klo,khi,mantel,mixed,gain,fiveCap⟩ := point
  have countOK : 0 < profileSizeCount A q.sum := by
    have weights := weight_histogram profileTypes S h profileTypes_nodup profileCover
      (fun t => if t.2 = q.sum then 1 else 0)
    change profileSizeCount A q.sum = ∑ v ∈ S, (if (h v).2 = q.sum then 1 else 0) at weights
    have eq : (h a).2 = q.sum := qCard.symm
    have low := single_le_sum (f := fun v => if (h v).2 = q.sum then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) ha
    rw [if_pos eq, ← weights] at low
    omega
  have kEq : profileDegree q = ∑ y ∈ I, b y :=
    weight_histogram coreTypes I c coreTypes_nodup (fun y hy => covers y (sub hy)) _
  have gEq : profileGain q = ∑ y ∈ I, coreMixedGain G S y :=
    weight_histogram coreTypes I c coreTypes_nodup (fun y hy => covers y (sub hy)) _
  have fEq : weight five coreTypes q = (I.filter (fun y => b y = 5)).card := by
    rw [card_filter]
    exact weight_histogram coreTypes I c coreTypes_nodup (fun y hy => covers y (sub hy)) _
  have nonnegative : 0 ≤ profileSlack q := by
    have point (y : V) (hy : y ∈ I) : b y+2 ≤ x y+coreMixedGain G S y := by
      have gain : coreMixedGain G S y = b y+2-x y := rfl
      omega
    have sum := sum_le_sum (s := I) point
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at sum
    have balance : (∑ y ∈ I, b y)+I.card ≤ (∑ y ∈ I, x y)+2 := by omega
    have signed : ((∑ y ∈ I, b y) : ℤ)+I.card ≤ ((∑ y ∈ I, x y) : ℤ)+2 := by
      exact_mod_cast balance
    unfold profileSlack
    change 0 ≤ 2+rowSum _ coreTypes (histogram coreTypes I c)
    rw [histogram_rowSum_weight _ _ _ _ coreTypes_nodup (fun y hy => covers y (sub hy))]
    simp only [c, sum_sub_distrib, ← Nat.cast_sum, sum_const, nsmul_eq_mul, mul_one]
    omega
  change q ∈ possibleProfiles B A
  apply List.mem_filter.mpr
  refine ⟨subcounts_complete (hist_mono coreTypes c sub) (qCard.trans_le hhi), ?_⟩
  simp only [allowsProfile, decide_eq_true_eq]
  rw [kEq, gEq, fEq]
  have mantleNat : 28-(14-I.card)^2/4 ≤ ∑ y ∈ I, b y := by omega
  exact ⟨qCard.symm ▸ hlo,qCard.symm ▸ hhi,countOK,qCard.symm ▸ max_le mantleNat klo,khi,
    qCard.symm ▸ mixed,qCard.symm ▸ gain,nonnegative,fiveCap⟩

def overlapLower : List ℕ → List ℕ → List ℕ → ℕ
  | n::ns, u::us, v::vs => u+v-n+overlapLower ns us vs
  | _,_,_ => 0

def overlapUpper : List ℕ → List ℕ → ℕ
  | u::us, v::vs => min u v+overlapUpper us vs
  | _,_ => 0

theorem typedOverlap_bounds (ts : List TypeCode) (code : V → TypeCode)
    {T I J : Finset V} (iT : I ⊆ T) (jT : J ⊆ T) :
    overlapLower (histogram ts T code) (histogram ts I code) (histogram ts J code) ≤
      (histogram ts (I∩J) code).sum ∧
    (histogram ts (I∩J) code).sum ≤ overlapUpper (histogram ts I code) (histogram ts J code) := by
  induction ts with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons t ts ih =>
    let A := I.filter (fun y => code y = t)
    let B := J.filter (fun y => code y = t)
    let U := T.filter (fun y => code y = t)
    have low : A.card+B.card-U.card ≤ (A∩B).card := by
      have sub : A∪B ⊆ U := union_subset (filter_subset_filter _ iT) (filter_subset_filter _ jT)
      have card := card_le_card sub
      have parts := card_union_add_card_inter A B
      omega
    have high : (A∩B).card ≤ min A.card B.card :=
      le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    have inter : (I∩J).filter (fun y => code y = t) = A∩B := by
      ext y
      simp only [A,B,mem_inter,mem_filter]
      tauto
    change A.card+B.card-U.card+_ ≤ ((I∩J).filter _).card+_ ∧
      ((I∩J).filter _).card+_ ≤ min A.card B.card+_
    rw [inter]
    exact ⟨add_le_add low ih.1,add_le_add high ih.2⟩

def allowsPair (core u v : List ℕ) (p : ℕ) : Bool :=
  decide (max 1 (overlapLower core u v) ≤ p ∧ p ≤ overlapUpper u v ∧ p ≤ min u.sum v.sum ∧
    (p < min u.sum v.sum ∨ u.sum = v.sum))

theorem actual_allowsPair (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) {ab : V × V} (hab : ab ∈ S.offDiag) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let q (a : V) := histogram coreTypes (coreProfile G T a) c
    allowsPair (histogram coreTypes T c) (q ab.1) (q ab.2) (commonRight G.Adj T ab).card = true := by
  let T := Sᶜ
  let I := coreProfile G T
  let b := degreeOn G T
  let x := degreeOn G S
  let c (y : V) := (b y,x y)
  let q (a : V) := histogram coreTypes (I a) c
  let p := (commonRight G.Adj T ab).card
  let B := histogram coreTypes T c
  have sub (a : V) : I a ⊆ T := filter_subset ..
  have types := core_28_type_parameters G S size tf ind cap minimum bad saturated edges
  have cover (y : V) (hy : y ∈ T) : c y ∈ coreTypes := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := types.1 y hy
    change 1 ≤ b y at h₁
    change b y ≤ 5 at h₂
    change 1 ≤ x y at h₃
    change b y ≤ x y+2 at h₄
    change 4 ≤ b y+x y at h₅
    change b y+x y ≤ 9 at h₆
    exact coreTypes_complete ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄ h₅ h₆
  have qCard (a : V) : (q a).sum = (I a).card :=
    histogram_total coreTypes (I a) c coreTypes_nodup fun y hy => cover y (sub a hy)
  have inter : commonRight G.Adj T ab = I ab.1 ∩ I ab.2 := by
    ext y
    simp only [I, commonRight, coreProfile, mem_inter, mem_filter]
    tauto
  have pSum : (histogram coreTypes (I ab.1 ∩ I ab.2) c).sum = p := by
    rw [← inter]
    exact histogram_total coreTypes _ c coreTypes_nodup fun y hy => cover y ((mem_filter.mp hy).1)
  have bounds := typedOverlap_bounds coreTypes c (sub ab.1) (sub ab.2)
  rw [pSum] at bounds
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
  have pos : 1 ≤ p := by
    obtain ⟨y,hy₁,hy₂⟩ := saturated ab.1 ab.2 ne (ind ab.1 ha ab.2 hb)
    have inside : y ∈ T := mem_compl.mpr fun hy => ind ab.1 ha y hy hy₁
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨inside,hy₁,hy₂⟩⟩
  have strict : p < min (I ab.1).card (I ab.2).card ∨ (I ab.1).card = (I ab.2).card := by
    have l : commonRight G.Adj T ab ⊆ I ab.1 := by rw [inter]; exact inter_subset_left
    have r : commonRight G.Adj T ab ⊆ I ab.2 := by rw [inter]; exact inter_subset_right
    by_cases eq : (I ab.1).card = (I ab.2).card
    · exact Or.inr eq
    · apply Or.inl
      apply lt_min
      · by_contra! full
        have equal := eq_of_subset_of_card_le l full
        have subset : I ab.1 ⊆ I ab.2 := by rw [← equal]; exact r
        exact eq (congrArg Finset.card (saturated_profile_eq_of_subset G S tf ind saturated ha subset))
      · by_contra! full
        have equal := eq_of_subset_of_card_le r full
        have subset : I ab.2 ⊆ I ab.1 := by rw [← equal]; exact l
        exact eq (congrArg Finset.card (saturated_profile_eq_of_subset G S tf ind saturated hb subset)).symm
  change allowsPair B (q ab.1) (q ab.2) p = true
  simp only [allowsPair,decide_eq_true_eq,qCard]
  have pCap : p ≤ min (I ab.1).card (I ab.2).card := by
    change (commonRight G.Adj T ab).card ≤ min (I ab.1).card (I ab.2).card
    rw [inter]
    exact le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  exact ⟨max_le pos bounds.1,bounds.2,pCap,strict⟩

end N5Reduction.Core28Histograms
