import WeightedSwitchBandedBoxes
import WeightedSwitchBandedModes
import WeightedSwitchRealize

namespace Erdos23SwitchSat
open Finset SimpleGraph N5Reduction Erdos23Dense
open scoped Classical

structure CheckedBandedMode (m : ℕ) (mode : SwitchMode) where
  seeds : List GraphSeed
  enough : ∀ seed ∈ seeds, m-25-mode.mass ≤ seed.target
  positive : ∀ seed ∈ seeds, ∀ w ∈ seed.weights, 1 ≤ w
  boxes : List (GainBox × BoxDual)
  cover : checkBoxCover (seeds.map GraphSeed.weights) (boxes.map Prod.fst) = true
  checked : boxes.all (fun a => a.2.checkWithBudget (8*(m-26)-7*mode.mass) mode a.1) = true

set_option maxHeartbeats 650000 in
theorem CheckedBandedMode.eliminates (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : ℕ) (edges : G.edgeFinset.card = m) (dense : 92 ≤ m) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 8)
    (checked : CheckedBandedMode m ⟨∑ a ∈ G.neighborFinset v, G.degree a,
      actualCoreCounts G ((G.neighborFinset v)ᶜ.erase v)⟩) : False := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let p := actualSwitchProfiles G S R
  let core := actualCoreCounts G R
  change CheckedBandedMode m ⟨H,core⟩ at checked
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  have vT : v ∈ T := by simp [T,S]
  have rCard : R.card = 16 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,sCard]
    decide
  have balance : H+e=m := (core_edges_and_degrees G S ind).trans edges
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
  have boundMix : (∑ a ∈ R, x a*coreMixedGain G S a) ≤ 8*(m-26)-7*H := by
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
  have singleton (a : V) (ha : a ∈ R) : G.degree a < m-25-H+2*x a := by
    have h := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simp only [sum_singleton] at h
    change 26+G.degree a ≤ e+2*x a at h
    omega
  have bounds := actual_profiles_fit_with_budget G S R H (8*(m-26)-7*H) (m-25-H) (fun a _ => minimum a) (fun a _ => maximum a)
    positive xTotal boundMix singleton
  let L := R.filter (fun a => 2*x a < G.degree a)
  change p.six.total ≤ core.six ∧ p.seven.total ≤ core.seven ∧ p.eight.total ≤ core.eight ∧
    p.six.threes = 0 ∧ p.fitsWithBudget core H (8*(m-26)-7*H) (m-25-H) ∧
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
    have enough : m-25-H ≤ seed.target := checked.enough seed inSeeds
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
  have fit' := baseLinearRowsWithBudget_hold (8*(m-26)-7*H) (m-25-H) ⟨H,core⟩ p c6 c7 c8 third hLow fit
  exact BoxDual.eliminatesWithBudget fit' third contained entry.2 (List.all_eq_true.mp checked.checked entry hEntry)


#print axioms CheckedBandedMode.eliminates
end Erdos23SwitchSat

