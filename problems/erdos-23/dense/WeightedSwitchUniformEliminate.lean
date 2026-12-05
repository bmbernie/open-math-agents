import WeightedSwitchUniformReplay
import WeightedSwitchUniformBoxes

/-! Apply the exact profile duals and the checked weighted switch seeds. -/
namespace Erdos23SwitchSat.Uniform

open Finset SimpleGraph N5Reduction
open scoped Classical

structure CheckedMode (mode : Mode) where
  seeds : List GraphSeed
  enough : ∀ seed ∈ seeds, mode.edges-25-mode.mass ≤ seed.target
  positive : ∀ seed ∈ seeds, ∀ w ∈ seed.weights, 1 ≤ w
  boxes : List (GainBox × List ℕ)
  cover : checkBoxCover (seeds.map GraphSeed.weights) (boxes.map Prod.fst) = true
  checked : boxes.all (fun a => checkCombination (boxRows mode a.1) a.2) = true

set_option maxHeartbeats 850000 in
theorem CheckedMode.eliminates (G : SimpleGraph V) (tf : G.CliqueFree 3) (m : ℕ)
    (edgeCount : G.edgeFinset.card=m) (mlo : 91 ≤ m) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 4 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (star : G.degree v=8 ∨ G.degree v=9)
    (cert : CheckedMode ⟨m,G.degree v,∑ a ∈ G.neighborFinset v, G.degree a⟩) : False := by
  let D := G.degree v
  let S := G.neighborFinset v
  let T : Finset V := Sᶜ
  let R := T.erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let mode : Mode := ⟨m,D,H⟩
  let p := graphPoint G S R
  change CheckedMode mode at cert
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = D := G.card_neighborFinset_eq_degree v
  change D=8 ∨ D=9 at star
  have vT : v ∈ T := by simp [T,S]
  have size : R.card+D=24 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,sCard]
    change 25-D-1+D=24
    omega
  have rCard : R.card ≤ 16 := by omega
  have balance : H+e=m := (core_edges_and_degrees G S ind).trans edgeCount
  have hHi : H ≤ m-26 := by
    have coreMin := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simp only [sum_empty,add_zero,mul_zero] at coreMin
    change 26 ≤ e at coreMin
    omega
  have degrees : (∑ a ∈ R, G.degree a)+D+H=2*m := by
    have erase := sum_erase_add (s := T) (fun a => G.degree a) vT
    have split := sum_add_sum_compl S (fun a => G.degree a)
    rw [G.sum_degrees_eq_twice_card_edges,edgeCount] at split
    change H+(∑ a ∈ T, G.degree a)=2*m at split
    change (∑ a ∈ R, G.degree a)+D=∑ a ∈ T, G.degree a at erase
    omega
  have vx : x v = D := by
    change degreeOn G S v=D
    rw [← coreProfile_card_eq_degreeOn]
    have same : coreProfile G S v = S := by ext a; simp [coreProfile,S]
    rw [same,sCard]
  have xTotal : (∑ a ∈ R, x a)+D=H := by
    have h := sum_erase_add (s := T) x vT
    rw [vx,complementary_degree_sum G S ind] at h
    exact h
  have positive (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h => (mem_compl.mp (mem_of_mem_erase ha)) ((G.mem_neighborFinset _ _).mpr h)
    obtain ⟨b,hvb,hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have boundMix : (∑ a ∈ R, x a*coreMixedGain G S a)+(D-1)*H ≤ (m-26)*D := by
    have split := degreeOn_parts G S v
    have zero : coreMixedGain G S v=0 := by
      change degreeOn G T v+2-x v=0
      change x v+degreeOn G T v=G.degree v at split
      omega
    have h := sum_erase_add (s := T) (fun a => x a*coreMixedGain G S a) vT
    simp only [zero,mul_zero,add_zero] at h
    have bound := core_clipped_sum G S tf ind bad
    rw [sCard] at bound
    change 26*D+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ D*e+H at bound
    rw [← h] at bound
    change 26*D+(∑ a ∈ R, x a*coreMixedGain G S a) ≤ D*e+H at bound
    rcases star with h8 | h9
    · rw [h8] at bound ⊢
      omega
    · rw [h9] at bound ⊢
      omega
  have singleton (a : V) (ha : a ∈ R) : G.degree a < m-25-H+2*x a := by
    have h := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simp only [sum_singleton] at h
    change 26+G.degree a ≤ e+2*x a at h
    omega
  have rows := graph_base_rows G S R m D H (fun a _ => minimum a) (fun a _ => maximum a)
    positive mlo star hHi size degrees xTotal boundMix singleton
  let L := R.filter (fun a => 2*x a < G.degree a)
  have counts (t : ℕ) : countGain G S R t = (L.filter (fun a => t ≤ G.degree a-2*x a)).card := by
    unfold countGain L
    rw [filter_filter]
  let reads : GainBox := fun i => countGain G S R (i.val+1)
  have monotone (i j : Fin 6) (h : i ≤ j) : reads j ≤ reads i := by
    change countGain G S R (j.val+1) ≤ countGain G S R (i.val+1)
    simp only [counts]
    apply card_le_card
    intro a ha
    obtain ⟨inside,lo⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨inside,(Nat.add_le_add_right (show i.val ≤ j.val from h) 1).trans lo⟩
  have upper (i : Fin 6) : reads i ≤ 16 := by
    change countGain G S R (i.val+1) ≤ 16
    rw [counts]
    exact (card_le_card ((filter_subset ..).trans (filter_subset ..))).trans rCard
  have missing (w : List ℕ) (hw : w ∈ cert.seeds.map GraphSeed.weights) :
      ¬ ∀ i, seedCounts w i ≤ reads i := by
    intro covers
    obtain ⟨seed,inSeeds,rfl⟩ := List.mem_map.mp hw
    have enough : m-25-H ≤ seed.target := cert.enough seed inSeeds
    have enoughEdges : e ≤ 25+seed.target := by omega
    apply seed.graph_eliminates G S tf ind bad L (fun _ ha => mem_of_mem_erase (mem_filter.mp ha).1)
      (fun _ ha => le_of_lt (mem_filter.mp ha).2) enoughEdges
    intro t
    by_cases small : t ≤ 6
    · by_cases pos : 1 ≤ t
      · let i : Fin 6 := ⟨t-1,by omega⟩
        have bound := covers i
        have eq : i.val+1=t := by change t-1+1=t; omega
        change (seed.weights.filter (fun w => decide (i.val+1 ≤ w))).length ≤
          countGain G S R (i.val+1) at bound
        rwa [eq,counts] at bound
      · have ht : t=0 := by omega
        subst t
        have positiveWeight (w : ℕ) (hw : w ∈ seed.weights) : 1 ≤ w := cert.positive seed inSeeds w hw
        have equal : seed.weights.filter (fun w => decide (1 ≤ w)) = seed.weights := by
          apply List.filter_eq_self.mpr
          intro w hw
          exact decide_eq_true (positiveWeight w hw)
        have bound := covers 0
        change (seed.weights.filter (fun w => decide (1 ≤ w))).length ≤ countGain G S R 1 at bound
        rw [equal,counts] at bound
        simpa using bound.trans (card_le_card (filter_subset (fun a => 1 ≤ G.degree a-2*x a) _))
    · have empty : seed.weights.filter (fun w => decide (t ≤ w)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w hw
        obtain ⟨inSeed,low⟩ := List.mem_filter.mp hw
        have := seed.bounded w inSeed
        have := of_decide_eq_true low
        omega
      simp [empty]
  obtain ⟨box,hBox,inside⟩ := checkBoxCover_sound (cert.seeds.map GraphSeed.weights)
    (cert.boxes.map Prod.fst) reads cert.cover monotone upper missing
  obtain ⟨entry,hEntry,rfl⟩ := List.mem_map.mp hBox
  have hold (row : LinearRow) (hr : row ∈ boxRows mode entry.1) : row.holds p := by
    rcases List.mem_append.mp hr with base | count
    · exact rows _ base
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp count
      rw [LinearRow.holds,counts_row_eval G S R (fun a _ => minimum a)
        (fun a _ => maximum a) positive _ _ (by omega)]
      change (countGain G S R (i.val+1) : ℤ) ≤ (entry.1 i : ℤ)
      exact_mod_cast inside i
  exact combination_eliminates _ _ (List.all_eq_true.mp cert.checked entry hEntry) p
    (graphPoint_nonneg G S R) hold

end Erdos23SwitchSat.Uniform




