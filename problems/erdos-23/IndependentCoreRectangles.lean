import IndependentCoreLocalSwitch

/-! Ordered incidences and rectangles across the two sides of a graph. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

section OrderedRectangles

variable {α β : Type*} (A : α → β → Prop) (S : Finset α) (T : Finset β)

noncomputable def commonRight (p : α × α) : Finset β :=
  T.filter fun y => A p.1 y ∧ A p.2 y

noncomputable def commonLeft (p : β × β) : Finset α :=
  S.filter fun x => A x p.1 ∧ A x p.2

theorem sum_commonRight :
    (∑ p ∈ S.offDiag, (commonRight A T p).card) =
      ∑ y ∈ T, ((S.filter fun x => A x y).offDiag).card := by
  have split (y : β) : (S.filter fun x => A x y).offDiag =
      S.offDiag.filter (fun p => A p.1 y ∧ A p.2 y) := by
    ext p
    simp only [mem_offDiag, mem_filter]
    tauto
  simp_rw [split, commonRight, card_filter]
  exact sum_comm

theorem sum_commonLeft :
    (∑ p ∈ T.offDiag, (commonLeft A S p).card) =
      ∑ x ∈ S, ((T.filter fun y => A x y).offDiag).card :=
  sum_commonRight (fun y x => A x y) T S

theorem sum_ordered_rectangles :
    (∑ p ∈ S.offDiag, (commonRight A T p).offDiag.card) =
      ∑ q ∈ T.offDiag, (commonLeft A S q).offDiag.card := by
  have splitR (p : α × α) : (commonRight A T p).offDiag =
      T.offDiag.filter (fun q => (A p.1 q.1 ∧ A p.2 q.1) ∧ (A p.1 q.2 ∧ A p.2 q.2)) := by
    ext q
    simp only [commonRight, mem_offDiag, mem_filter]
    tauto
  have splitL (q : β × β) : (commonLeft A S q).offDiag =
      S.offDiag.filter (fun p => (A p.1 q.1 ∧ A p.2 q.1) ∧ (A p.1 q.2 ∧ A p.2 q.2)) := by
    ext p
    simp only [commonLeft, mem_offDiag, mem_filter]
    tauto
  simp_rw [splitR, splitL, card_filter]
  exact sum_comm

theorem card_offDiag_mul {γ : Type*} (U : Finset γ) :
    U.offDiag.card = U.card * (U.card - 1) := by
  rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

theorem sum_offDiag_swap {γ : Type*} (U : Finset γ) (f : γ × γ → ℕ) :
    (∑ p ∈ U.offDiag, f p.swap) = ∑ p ∈ U.offDiag, f p := by
  have closed {p : γ × γ} (hp : p ∈ U.offDiag) : p.swap ∈ U.offDiag := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨h₂, h₁, h₃.symm⟩
  exact sum_bij (fun p _ => p.swap) (fun _ hp => closed hp)
    (fun p _ q _ equal => by simpa only [Prod.swap_swap] using congrArg Prod.swap equal)
    (fun p hp => ⟨p.swap, closed hp, Prod.swap_swap p⟩) (fun _ _ => rfl)

theorem sum_offDiag_eq_erase {γ : Type*} [DecidableEq γ] (U : Finset γ) (f : γ × γ → ℕ) :
    (∑ p ∈ U.offDiag, f p) = ∑ x ∈ U, ∑ y ∈ U.erase x, f (x, y) := by
  classical
  have pairs : U.offDiag = (U ×ˢ U).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp only [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [pairs, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  have inner : U.erase x = U.filter (fun y => x ≠ y) := by
    ext y
    simp [ne_comm, and_comm]
  rw [inner, sum_filter]

end OrderedRectangles

theorem coreProfile_card_eq_degreeOn (G : SimpleGraph V) (T : Finset V) (x : V) :
    (coreProfile G T x).card = degreeOn G T x := by
  rw [coreProfile, card_filter, degreeOn]
  rfl

theorem profile_weight_sum (G : SimpleGraph V) (S T : Finset V) (f : V → ℕ) :
    (∑ a ∈ S, ∑ y ∈ coreProfile G T a, f y) =
      ∑ y ∈ T, degreeOn G S y * f y := by
  simp_rw [coreProfile, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by
    rw [degreeOn, sum_mul]
    exact sum_congr rfl fun a _ => by by_cases hadj : G.Adj a y <;> simp [w, G.adj_comm y a, hadj]

theorem coreProfile_overlap_row (G : SimpleGraph V) (S T : Finset V)
    {a : V} (ha : a ∈ S) :
    (∑ b ∈ S.erase a, (commonRight G.Adj T (a,b)).card) + (coreProfile G T a).card =
      ∑ y ∈ coreProfile G T a, degreeOn G S y := by
  let I := coreProfile G T a
  let p (b : V) := (commonRight G.Adj T (a,b)).card
  have count (b : V) : p b = degreeOn G I b := by
    rw [← coreProfile_card_eq_degreeOn]
    change (commonRight G.Adj T (a,b)).card = (coreProfile G I b).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, I, coreProfile, and_assoc]
  have diag : p a = I.card := by
    change (commonRight G.Adj T (a,a)).card = (coreProfile G T a).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, coreProfile]
  have sum : (∑ b ∈ S, p b) = ∑ y ∈ I, degreeOn G S y := by
    simp_rw [count, degreeOn]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by simp only [w, G.adj_comm b y]
  change (S.erase a).sum p + I.card = ∑ y ∈ I, degreeOn G S y
  rw [← diag, sum_erase_add S p ha, sum]

theorem card_core_nonadj (G : SimpleGraph V) (T : Finset V) :
    (T.offDiag.filter fun p => ¬ G.Adj p.1 p.2).card +
      2 * (G.induce T).edgeFinset.card = T.offDiag.card := by
  have partition := card_filter_add_card_filter_not (s := T.offDiag) (p := fun p => G.Adj p.1 p.2)
  have subset : (T.offDiag.filter fun p => G.Adj p.1 p.2) =
      (T ×ˢ T).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_product]
    exact ⟨fun ⟨⟨ha,hb,_⟩,hadj⟩ => ⟨⟨ha,hb⟩,hadj⟩,
      fun ⟨⟨ha,hb⟩,hadj⟩ => ⟨⟨ha,hb,hadj.ne⟩,hadj⟩⟩
  rw [subset, card_filter, sum_product] at partition
  change (∑ x ∈ T, degreeOn G T x) + _ = _ at partition
  rw [induced_degree_sum, add_comm] at partition
  exact partition

theorem core_loss_of_independent_side (G : SimpleGraph V) {I T : Finset V} (sub : I ⊆ T)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    let color : Col := fun x => if x ∈ I then 0 else 1
    loss G color T + 2 * (∑ x ∈ I, degreeOn G T x) = 2 * (G.induce T).edgeFinset.card := by
  classical
  let color : Col := fun x => if x ∈ I then 0 else 1
  let J := T \ I
  have dis : Disjoint I J := disjoint_sdiff
  have cover : I ∪ J = T := union_sdiff_of_subset sub
  have iSum {W : Finset V} (x : V) (hx : x ∈ I) :
      (∑ y ∈ W, mono G color x y) = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hy : y ∈ I
    · simp [mono, color, hx, hy, w, ind x hx y hy]
    · simp [mono, color, hx, hy]
  have jmiss (x : V) (hx : x ∈ J) : x ∉ I := (mem_sdiff.mp hx).2
  have jSum {x : V} (hx : x ∈ J) :
      (∑ y ∈ T, mono G color x y) = ∑ y ∈ J, w G x y := by
    rw [← cover, sum_union dis]
    have zero : (∑ y ∈ I, mono G color x y) = 0 :=
      sum_eq_zero fun y hy => by simp [mono, color, jmiss x hx, hy]
    rw [zero, zero_add]
    exact sum_congr rfl fun y hy => by simp [mono, color, jmiss x hx, jmiss y hy]
  have rem : loss G color T = ∑ x ∈ J, ∑ y ∈ J, w G x y := by
    unfold loss total
    rw [← cover, sum_union dis]
    rw [sum_eq_zero (fun x hx => iSum x hx), zero_add]
    exact sum_congr rfl fun x hx => by rw [cover, jSum hx]
  have crossI {x : V} (hx : x ∈ I) : degreeOn G T x = ∑ y ∈ J, w G x y := by
    unfold degreeOn
    rw [← cover, sum_union dis, sum_eq_zero (fun y hy => by simp [w, ind x hx y hy]), zero_add]
  have balance := induced_degree_sum G T
  rw [← cover, sum_union dis, cover] at balance
  have crossJ :
      (∑ x ∈ J, degreeOn G T x) =
        (∑ x ∈ I, degreeOn G T x) + loss G color T := by
    conv_lhs =>
      congr
      · skip
      · ext x
        rw [degreeOn, ← cover, sum_union dis]
    rw [sum_add_distrib, rem, sum_comm (s := J) (t := I)]
    congr 1
    exact sum_congr rfl fun x hx => by
      rw [crossI hx]
      exact sum_congr rfl fun y _ => by simp only [w, G.adj_comm y x]
  change loss G color T + 2 * (∑ x ∈ I, degreeOn G T x) = _
  omega

theorem coreProfile_cut_overlap (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (bad : ∀ c, 52 ≤ loss G c univ) {a : V} (ha : a ∈ S) :
    let T := Sᶜ
    let h (b : V) := (coreProfile G T b).card
    let p (a b : V) := (commonRight G.Adj T (a,b)).card
    26 + (∑ y ∈ coreProfile G T a, degreeOn G T y) +
      (∑ b ∈ S.erase a, (2*p a b - h b)) ≤
      (G.induce T).edgeFinset.card + ∑ b ∈ S.erase a, p a b := by
  classical
  let T := Sᶜ
  let I := coreProfile G T a
  let h (b : V) := (coreProfile G T b).card
  let p (a b : V) := (commonRight G.Adj T (a,b)).card
  let c : Col := fun y => if y ∈ I then 0 else 1
  have sub : I ⊆ T := filter_subset ..
  have bound := coreProfile_loss G S ind bad c
  have split := core_loss_of_independent_side G sub (coreProfile_independent G tf T a)
  change loss G c T + 2 * (∑ y ∈ I, degreeOn G T y) = 2 * (G.induce T).edgeFinset.card at split
  have zero (b : V) :
      ((coreProfile G T b).filter (fun y => c y = 0)).card = p a b := by
    congr 1
    ext y
    simp [c, I, coreProfile, commonRight, and_left_comm, and_comm, and_assoc]
  have one (b : V) :
      ((coreProfile G T b).filter (fun y => c y = 1)).card = h b - p a b := by
    have partition := card_filter_add_card_filter_not (s := coreProfile G T b) (p := fun y => c y = 0)
    rw [zero] at partition
    have complement : ((coreProfile G T b).filter (fun y => c y = 1)) =
        (coreProfile G T b).filter (fun y => c y ≠ 0) := by
      ext y
      by_cases hy : y ∈ I <;> simp [c, hy]
    rw [complement]
    change p a b + _ = h b at partition
    exact Nat.eq_sub_of_add_eq (by simpa only [add_comm] using partition)
  change 52 ≤ loss G c T + 2 * ∑ b ∈ S, min
    (((coreProfile G T b).filter (fun y => c y = 0)).card)
    (((coreProfile G T b).filter (fun y => c y = 1)).card) at bound
  simp_rw [zero, one] at bound
  have diag : p a a = h a := by
    change (commonRight G.Adj T (a,a)).card = (coreProfile G T a).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, coreProfile]
  have removed := sum_erase_add S (fun b => min (p a b) (h b-p a b)) ha
  rw [diag, Nat.sub_self, _root_.min_zero] at removed
  rw [add_zero] at removed
  rw [← removed] at bound
  have points (b : V) : min (p a b) (h b - p a b) + (2*p a b-h b) = p a b := by
    have le : p a b ≤ h b := card_le_card fun y hy => by
      simp only [commonRight, mem_filter] at hy
      exact mem_filter.mpr ⟨hy.1, hy.2.2⟩
    by_cases hp : p a b ≤ h b - p a b
    · rw [min_eq_left hp]
      omega
    · rw [min_eq_right (by omega)]
      omega
  have sums := sum_congr (s₁ := S.erase a) rfl (fun b _ => points b)
  rw [sum_add_distrib] at sums
  change 26 + (∑ y ∈ I, degreeOn G T y) + (∑ b ∈ S.erase a, (2*p a b-h b)) ≤
    (G.induce T).edgeFinset.card + (S.erase a).sum (p a)
  omega

end N5Reduction
