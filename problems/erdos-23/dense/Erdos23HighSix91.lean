import Erdos23DegreeEight91
import WeightedSwitchGraph
import WeightedSwitchRealize
import WeightedSwitchBoxes

/-! Select a maximum-mass degree-eight neighborhood when many vertices have degree six. -/

namespace Erdos23SwitchSat

open Finset SimpleGraph N5Reduction
open scoped Classical

private theorem near_count_sum_le (G : SimpleGraph V) (A B : Finset V) :
    (∑ a ∈ A, (B.filter (G.Adj a)).card) ≤ ∑ b ∈ B, G.degree b := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← card_filter,← G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro a ha
  exact (G.mem_neighborFinset b a).mpr (mem_filter.mp ha).2.symm

private theorem degree_group_counts (G : SimpleGraph V) (U : Finset V)
    (lo : ∀ a ∈ U, 6 ≤ G.degree a) (hi : ∀ a ∈ U, G.degree a ≤ 8) :
    let c := actualCoreCounts G U
    c.six+c.seven+c.eight = U.card ∧
      6*c.six+7*c.seven+8*c.eight = ∑ a ∈ U, G.degree a := by
  let c := actualCoreCounts G U
  have point (a : V) (ha : a ∈ U) :
      (if G.degree a=6 then 1 else 0)+(if G.degree a=7 then 1 else 0)+(if G.degree a=8 then 1 else 0)=1 ∧
      6*(if G.degree a=6 then 1 else 0)+7*(if G.degree a=7 then 1 else 0)+
        8*(if G.degree a=8 then 1 else 0)=G.degree a := by
    have := lo a ha
    have := hi a ha
    rcases (show G.degree a = 6 ∨ G.degree a = 7 ∨ G.degree a = 8 by omega) with h | h | h <;>
      simp [h]
  have groups := sum_congr (s₁ := U) rfl (fun a ha => (point a ha).1)
  have weighted := sum_congr (s₁ := U) rfl (fun a ha => (point a ha).2)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at groups weighted
  exact ⟨groups,weighted⟩

private theorem crossing_degree_sum_le_65 (G : SimpleGraph V) (U : Finset V)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ) :
    (∑ a ∈ U, degreeOn G Uᶜ a) ≤ 65 := by
  have switched := Erdos23Dense.cut_switch G ∅ U (by simp) (by simp)
  have base := bad (Erdos23Dense.side U)
  have cut : loss G (Erdos23Dense.side U) univ + 2*(∑ a ∈ U, G.degree a) =
      2*G.edgeFinset.card + 2*mass G U := by
    simpa [degreeOn] using switched
  have parts := sum_congr (s₁ := U) rfl (fun a _ => degreeOn_parts G U a)
  rw [sum_add_distrib] at parts
  change mass G U + (∑ a ∈ U, degreeOn G Uᶜ a) = _ at parts
  omega

set_option maxHeartbeats 1000000 in
theorem choose_degree_eight_mode_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (someSix : 1 ≤ (univ.filter (fun a => G.degree a = 6)).card) :
    ∃ v : V, G.degree v = 8 ∧
      let mode : SwitchMode := ⟨(∑ a ∈ G.neighborFinset v, G.degree a),
        actualCoreCounts G ((G.neighborFinset v)ᶜ.erase v)⟩
      mode ∈ allCandidateModes ∧ ((6 ≤ (univ.filter (fun a => G.degree a = 6)).card) →
        57 ≤ mode.mass ∧ mode ∈ candidateModes) := by
  let F₆ := univ.filter (fun a => G.degree a = 6)
  let F₇ := univ.filter (fun a => G.degree a = 7)
  let F₈ := univ.filter (fun a => G.degree a = 8)
  let k := F₆.card
  let b := F₈.card
  let c := F₇.card
  let H (v : V) := ∑ a ∈ G.neighborFinset v, G.degree a
  obtain ⟨counts,weight⟩ := degree_group_counts G univ (fun a _ => minimum a) (fun a _ => maximum a)
  rw [G.sum_degrees_eq_twice_card_edges,m] at weight
  change k+c+b=25 at counts
  change 6*k+7*c+8*b=182 at weight
  change 1 ≤ k at someSix
  have num8 : b = 7+k := by omega
  have num7 : c = 18-2*k := by omega
  have cap : k ≤ 9 := by omega
  obtain ⟨v,hv,maximumMass⟩ := exists_max_image F₈ H (card_pos.mp (show 0 < F₈.card by omega))
  have dv : G.degree v = 8 := (mem_filter.mp hv).2
  have hUpper := degree_eight_neighbor_mass_91 G tf m bad minimum
    (fun a => (maximum a).trans (by decide)) v dv
  change H v ≤ 59 at hUpper
  have profile_eq (a : V) (ha : a ∈ F₈) :
      H a+2*(F₆.filter (G.Adj a)).card+(F₇.filter (G.Adj a)).card=64 := by
    let U := G.neighborFinset a
    have size : U.card = 8 := (G.card_neighborFinset_eq_degree a).trans (mem_filter.mp ha).2
    obtain ⟨c,w⟩ := degree_group_counts G U (fun a _ => minimum a) (fun a _ => maximum a)
    have eq (d : ℕ) :
        (univ.filter (fun v => G.degree v = d)).filter (G.Adj a) =
          U.filter (fun v => G.degree v = d) := by
      ext v
      simp [U,and_comm]
    rw [size] at c
    change H a+2*((univ.filter (fun v => G.degree v = 6)).filter (G.Adj a)).card+
      ((univ.filter (fun v => G.degree v = 7)).filter (G.Adj a)).card=64
    rw [eq 6,eq 7]
    change H a+2*(actualCoreCounts G U).six+(actualCoreCounts G U).seven=64
    change 6*(actualCoreCounts G U).six+7*(actualCoreCounts G U).seven+8*(actualCoreCounts G U).eight=H a at w
    omega
  have total := sum_congr (s₁ := F₈) rfl profile_eq
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have low6 : (∑ a ∈ F₈, (F₆.filter (G.Adj a)).card) ≤ 6*k := by
    have h := near_count_sum_le G F₈ F₆
    have eq (a : V) (ha : a ∈ F₆) : G.degree a = 6 := (mem_filter.mp ha).2
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at h
    exact h
  have low7 : (∑ a ∈ F₈, (F₇.filter (G.Adj a)).card) ≤ 7*c := by
    have h := near_count_sum_le G F₈ F₇
    have eq (a : V) (ha : a ∈ F₇) : G.degree a = 7 := (mem_filter.mp ha).2
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at h
    exact h
  have allMass := sum_le_sum (s := F₈) maximumMass
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at allMass
  change (∑ a ∈ F₈, H a)+2*(∑ a ∈ F₈, (F₆.filter (G.Adj a)).card)+
    (∑ a ∈ F₈, (F₇.filter (G.Adj a)).card)=b*64 at total
  change (∑ a ∈ F₈, H a) ≤ b*H v at allMass
  have union : F₆ ∪ F₇ = F₈ᶜ := by
    ext a
    simp only [F₆,F₇,F₈,mem_union,mem_filter,mem_univ,true_and,mem_compl]
    have := minimum a
    have := maximum a
    omega
  have disjoint : Disjoint F₆ F₇ := by
    rw [Finset.disjoint_left]
    intro a h₆ h₇
    have r₆ : G.degree a=6 := (mem_filter.mp h₆).2
    have r₇ : G.degree a=7 := (mem_filter.mp h₇).2
    omega
  have outsideEq (a : V) :
      (F₆.filter (G.Adj a)).card+(F₇.filter (G.Adj a)).card = degreeOn G F₈ᶜ a := by
    rw [← card_union_of_disjoint (disjoint.mono (filter_subset ..) (filter_subset ..)),
      ← filter_union,union,← coreProfile_card_eq_degreeOn]
    rfl
  have cross := sum_congr (s₁ := F₈) rfl (fun a _ => outsideEq a)
  rw [sum_add_distrib] at cross
  have crossBound := crossing_degree_sum_le_65 G F₈ m bad
  change F₈.sum (degreeOn G F₈ᶜ) ≤ 65 at crossBound
  rw [← cross] at crossBound
  have estimate : b*64 ≤ b*H v+65+6*k := by omega
  have lower : 56 ≤ H v := by
    by_contra! tooSmall
    have mul := Nat.mul_le_mul_left b (show H v ≤ 55 by omega)
    rw [num8] at estimate mul
    omega
  have high5 (atLeast : 5 ≤ k) : 57 ≤ H v := by
    by_contra! tooSmall
    have mul := Nat.mul_le_mul_left b (show H v ≤ 56 by omega)
    rw [num8] at estimate mul
    omega
  have high9 (allSix : k = 9) : 58 ≤ H v := by
    rw [num8,allSix] at total allMass
    rw [num7,allSix] at low7
    omega
  let S := G.neighborFinset v
  let R := (Sᶜ : Finset V).erase v
  let sc := actualCoreCounts G S
  let rc := actualCoreCounts G R
  obtain ⟨ss,sm⟩ := degree_group_counts G S (fun a _ => minimum a) (fun a _ => maximum a)
  have size : S.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  change sc.six+sc.seven+sc.eight = S.card at ss
  change 6*sc.six+7*sc.seven+8*sc.eight = H v at sm
  rw [size] at ss
  have vOut : v ∈ (Sᶜ : Finset V) := by simp [S]
  have degreeSplit (d : ℕ) :
      (S.filter (fun a => G.degree a=d)).card+(R.filter (fun a => G.degree a=d)).card+
        (if d=8 then 1 else 0)= (univ.filter (fun a => G.degree a=d)).card := by
    have parts := sum_add_sum_compl S (fun a => if G.degree a=d then (1 : ℕ) else 0)
    have tail := sum_erase_add (s := (Sᶜ : Finset V)) (fun a => if G.degree a=d then (1 : ℕ) else 0) vOut
    have swap : (if 8=d then 1 else 0 : ℕ) = (if d=8 then 1 else 0) := by
      by_cases h : d=8
      · simp [h]
      · simp [h,Ne.symm h]
    rw [dv,swap] at tail
    simp only [← card_filter] at parts tail
    change (R.filter (fun a => G.degree a=d)).card+(if d=8 then 1 else 0)=
      ((Sᶜ : Finset V).filter (fun a => G.degree a=d)).card at tail
    omega
  have eq6 : sc.six+rc.six=k := by simpa [sc,rc,actualCoreCounts,k,F₆] using degreeSplit 6
  have eq7 : sc.seven+rc.seven=c := by simpa [sc,rc,actualCoreCounts,c,F₇] using degreeSplit 7
  have eq8 : sc.eight+rc.eight+1=b := by simpa [sc,rc,actualCoreCounts,b,F₈] using degreeSplit 8
  have rcEq : (⟨k-sc.six,18-2*k-sc.seven,7+k-sc.eight-1⟩ : CoreCounts) = rc := by
    have six : k-sc.six = rc.six := by omega
    have seven : 18-2*k-sc.seven = rc.seven := by omega
    have eight : 7+k-sc.eight-1 = rc.eight := by omega
    rw [six,seven,eight]
  have mode := allCandidateModes_mem k sc.six sc.seven sc.eight (H v) someSix cap (by omega)
    (by omega) (by omega) ss sm.symm lower hUpper high5 high9
  rw [rcEq] at mode
  refine ⟨v,dv,mode,?_⟩
  intro many
  change 6 ≤ k at many
  have old := candidateModes_mem k sc.six sc.seven sc.eight (H v) many cap (by omega)
    (by omega) (by omega) ss sm.symm lower hUpper (fun h => high5 (by omega)) high9
  rw [rcEq] at old
  exact ⟨high5 (by omega),old⟩

theorem high_six_mode_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (many : 6 ≤ (univ.filter (fun a => G.degree a = 6)).card) :
    ∃ v : V, G.degree v = 8 ∧
      (⟨(∑ a ∈ G.neighborFinset v, G.degree a),
        actualCoreCounts G ((G.neighborFinset v)ᶜ.erase v)⟩ : SwitchMode) ∈ candidateModes := by
  obtain ⟨v,dv,_,old⟩ := choose_degree_eight_mode_91 G tf m bad minimum maximum (by omega)
  exact ⟨v,dv,(old many).2⟩

structure CheckedMode (mode : SwitchMode) where
  seeds : List GraphSeed
  enough : ∀ seed ∈ seeds, 66-mode.mass ≤ seed.target
  positive : ∀ seed ∈ seeds, ∀ w ∈ seed.weights, 1 ≤ w
  boxes : List (GainBox × BoxDual)
  cover : checkBoxCover (seeds.map GraphSeed.weights) (boxes.map Prod.fst) = true
  checked : boxes.all (fun a => a.2.check mode a.1) = true

set_option maxHeartbeats 650000 in
theorem CheckedMode.eliminates_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 8)
    (checked : CheckedMode ⟨∑ a ∈ G.neighborFinset v, G.degree a,
      actualCoreCounts G ((G.neighborFinset v)ᶜ.erase v)⟩) : False := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let p := actualSwitchProfiles G S R
  let core := actualCoreCounts G R
  change CheckedMode ⟨H,core⟩ at checked
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  have vT : v ∈ T := by simp [T,S]
  have rCard : R.card = 16 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,sCard]
    decide
  have balance : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have hHi : H ≤ 59 := degree_eight_neighbor_mass_91 G tf m bad minimum
    (fun a => (maximum a).trans (by decide)) v dv
  have hLow : 8 ≤ H := by
    have least := sum_le_sum (s := S) fun a _ => minimum a
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sCard] at least
    change 8*6 ≤ H at least
    omega
  have vx : x v = 8 := by
    change degreeOn G S v = 8
    rw [← coreProfile_card_eq_degreeOn]
    have same : coreProfile G S v = S := by ext a; simp [coreProfile,S]
    rw [same,sCard]
  have xTotal : (∑ a ∈ R, x a) = H-8 := by
    have h := sum_erase_add (s := T) x vT
    rw [vx,complementary_degree_sum G S ind] at h
    change (∑ a ∈ R, x a)+8 = H at h
    omega
  have positive (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h => (mem_compl.mp (mem_of_mem_erase ha)) (G.mem_neighborFinset _ _ |>.mpr h)
    obtain ⟨b,hvb,hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have boundMix : (∑ a ∈ R, x a*coreMixedGain G S a) ≤ 520-7*H := by
    have split := degreeOn_parts G S v
    have zero : coreMixedGain G S v = 0 := by
      change degreeOn G T v+2-x v = 0
      change x v+degreeOn G T v = G.degree v at split
      omega
    have h := sum_erase_add (s := T) (fun a => x a*coreMixedGain G S a) vT
    simp only [zero,mul_zero,add_zero] at h
    have bound := core_clipped_sum G S tf ind bad
    rw [sCard] at bound
    change 26*8+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ 8*e+H at bound
    rw [← h] at bound
    change 26*8+(∑ a ∈ R, x a*coreMixedGain G S a) ≤ 8*e+H at bound
    omega
  have singleton (a : V) (ha : a ∈ R) : G.degree a < 66-H+2*x a := by
    have h := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simp only [sum_singleton] at h
    change 26+G.degree a ≤ e+2*x a at h
    omega
  have bounds := actual_profiles_fit G S R H (fun a _ => minimum a) (fun a _ => maximum a)
    positive xTotal boundMix singleton hHi
  let L := R.filter (fun a => 2*x a < G.degree a)
  change p.six.total ≤ core.six ∧ p.seven.total ≤ core.seven ∧ p.eight.total ≤ core.eight ∧
    p.six.threes = 0 ∧ p.fits core H ∧
    (∀ t, p.capacity t = (L.filter (fun a => t ≤ G.degree a-2*x a)).card) at bounds
  obtain ⟨c6,c7,c8,third,fit,weights⟩ := bounds
  have monotone (i j : Fin 6) (h : i ≤ j) : profileCounts p j ≤ profileCounts p i := by
    change p.capacity (j.val+1) ≤ p.capacity (i.val+1)
    simp only [weights]
    apply card_le_card
    intro a ha
    obtain ⟨inL,lo⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨inL,(Nat.add_le_add_right (show i.val ≤ j.val from h) 1).trans lo⟩
  have upper (i : Fin 6) : profileCounts p i ≤ 16 := by
    change p.capacity (i.val+1) ≤ 16
    rw [weights,← rCard]
    exact card_le_card ((filter_subset ..).trans (filter_subset ..))
  have missing (w : List ℕ) (hw : w ∈ checked.seeds.map GraphSeed.weights) :
      ¬ ∀ i, seedCounts w i ≤ profileCounts p i := by
    intro covers
    obtain ⟨seed,inSeeds,rfl⟩ := List.mem_map.mp hw
    have enough : 66-H ≤ seed.target := checked.enough seed inSeeds
    have enoughEdges : e ≤ 25+seed.target := by omega
    apply seed.graph_eliminates G S tf ind bad L (fun _ ha => mem_of_mem_erase (mem_filter.mp ha).1)
      (fun _ ha => le_of_lt (mem_filter.mp ha).2) enoughEdges
    intro t
    by_cases small : t ≤ 6
    · by_cases pos : 1 ≤ t
      · let i : Fin 6 := ⟨t-1,by omega⟩
        have bound := covers i
        have eq : i.val+1=t := by change t-1+1=t; omega
        change (seed.weights.filter (fun w => decide (i.val+1 ≤ w))).length ≤ p.capacity (i.val+1) at bound
        rwa [eq,weights] at bound
      · have ht : t = 0 := by omega
        subst t
        have positiveWeight (w : ℕ) (hw : w ∈ seed.weights) : 1 ≤ w := checked.positive seed inSeeds w hw
        have equal : seed.weights.filter (fun w => decide (1 ≤ w)) = seed.weights := by
          apply List.filter_eq_self.mpr
          intro w hw
          exact decide_eq_true (positiveWeight w hw)
        have bound := covers 0
        change (seed.weights.filter (fun w => decide (1 ≤ w))).length ≤ p.capacity 1 at bound
        rw [equal,weights] at bound
        simpa using bound.trans (card_le_card (filter_subset (fun a => 1 ≤ G.degree a-2*x a) _))
    · have empty : seed.weights.filter (fun w => decide (t ≤ w)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w hw
        obtain ⟨inSeed,low⟩ := List.mem_filter.mp hw
        have := seed.bounded w inSeed
        have := of_decide_eq_true low
        omega
      simp [empty]
  obtain ⟨box,hBox,contained⟩ := checkBoxCover_sound (checked.seeds.map GraphSeed.weights)
    (checked.boxes.map Prod.fst) (profileCounts p) checked.cover monotone upper missing
  obtain ⟨entry,hEntry,rfl⟩ := List.mem_map.mp hBox
  have fit' := baseLinearRows_hold ⟨H,core⟩ p c6 c7 c8 third hLow hHi fit
  exact BoxDual.eliminates fit' third contained entry.2 (List.all_eq_true.mp checked.checked entry hEntry)

theorem many_degree_six_impossible_91_of_checked_modes (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (many : 6 ≤ (univ.filter (fun a => G.degree a = 6)).card)
    (covered : ∀ mode ∈ candidateModes, Nonempty (CheckedMode mode)) : False := by
  obtain ⟨v,dv,mode⟩ := high_six_mode_91 G tf m bad minimum maximum many
  obtain ⟨modeCheck⟩ := covered _ mode
  exact CheckedMode.eliminates_91 G tf m bad minimum maximum saturated v dv modeCheck

end Erdos23SwitchSat
