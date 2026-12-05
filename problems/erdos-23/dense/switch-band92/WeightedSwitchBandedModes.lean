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

private theorem crossing_degree_sum_le_cut_budget (G : SimpleGraph V) (U : Finset V)
    (m : ℕ) (edges : G.edgeFinset.card = m) (bad : ∀ c, 52 ≤ loss G c univ) :
    (∑ a ∈ U, degreeOn G Uᶜ a) ≤ m-26 := by
  have switched := Erdos23Dense.cut_switch G ∅ U (by simp) (by simp)
  have base := bad (Erdos23Dense.side U)
  have cut : loss G (Erdos23Dense.side U) univ + 2*(∑ a ∈ U, G.degree a) =
      2*G.edgeFinset.card + 2*mass G U := by
    simpa [degreeOn] using switched
  have parts := sum_congr (s₁ := U) rfl (fun a _ => degreeOn_parts G U a)
  rw [sum_add_distrib] at parts
  change mass G U + (∑ a ∈ U, degreeOn G Uᶜ a) = _ at parts
  omega

def degreeEightMassLower (m k : ℕ) : ℕ :=
  64 - min (m - 26 + 6*k) (12*k + 7*(200-2*m-2*k)) / (2*m-175+k)

def degreeEightModes (m : ℕ) : List SwitchMode :=
  (List.range (101-m)).flatMap fun k =>
    let n7 := 200-2*m-2*k
    let n8 := 2*m-175+k
    (List.range (k+1)).flatMap fun s6 =>
      (List.range (n7+1)).filterMap fun s7 =>
        let s8 := 8-s6-s7
        let H := 6*s6+7*s7+8*s8
        if s6+s7 ≤ 8 ∧ s8 < n8 ∧ degreeEightMassLower m k ≤ H then
          some ⟨H,⟨k-s6,n7-s7,n8-s8-1⟩⟩
        else none

set_option maxHeartbeats 1000000 in
theorem choose_degree_eight_banded_mode (G : SimpleGraph V) (m : ℕ)
    (edges : G.edgeFinset.card = m) (dense : 92 ≤ m) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8) :
    ∃ v : V, G.degree v = 8 ∧
      let mode : SwitchMode := ⟨(∑ a ∈ G.neighborFinset v, G.degree a),
        actualCoreCounts G ((G.neighborFinset v)ᶜ.erase v)⟩
      mode ∈ degreeEightModes m := by

  let F₆ := univ.filter (fun a => G.degree a = 6)
  let F₇ := univ.filter (fun a => G.degree a = 7)
  let F₈ := univ.filter (fun a => G.degree a = 8)
  let k := F₆.card
  let b := F₈.card
  let c := F₇.card
  let H (v : V) := ∑ a ∈ G.neighborFinset v, G.degree a
  obtain ⟨counts,weight⟩ := degree_group_counts G univ (fun a _ => minimum a) (fun a _ => maximum a)
  rw [G.sum_degrees_eq_twice_card_edges,edges] at weight
  change k+c+b=25 at counts
  change 6*k+7*c+8*b=2*m at weight
  have num8 : b = 2*m-175+k := by omega
  have num7 : c = 200-2*m-2*k := by omega
  have cap : k < 101-m := by omega
  obtain ⟨v,hv,maximumMass⟩ := exists_max_image F₈ H (card_pos.mp (show 0 < F₈.card by omega))
  have dv : G.degree v = 8 := (mem_filter.mp hv).2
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
  have crossBound := crossing_degree_sum_le_cut_budget G F₈ m edges bad
  change F₈.sum (degreeOn G F₈ᶜ) ≤ m-26 at crossBound
  rw [← cross] at crossBound
  have estimate₁ : b*64 ≤ b*H v+(m-26+6*k) := by omega
  have estimate₂ : b*64 ≤ b*H v+(12*k+7*c) := by omega
  have estimate : (64-H v)*b ≤ min (m-26+6*k) (12*k+7*c) := by
    rw [Nat.mul_comm (64-H v) b, Nat.mul_sub_left_distrib]
    exact le_min (by omega) (by omega)
  have lower : degreeEightMassLower m k ≤ H v := by
    have pos : 0 < b := by omega
    have divBound := (Nat.le_div_iff_mul_le pos).2 estimate
    rw [num8, num7] at divBound
    unfold degreeEightMassLower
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
  have rcEq : (⟨k-sc.six,200-2*m-2*k-sc.seven,2*m-175+k-sc.eight-1⟩ : CoreCounts) = rc := by
    have six : k-sc.six = rc.six := by omega
    have seven : 200-2*m-2*k-sc.seven = rc.seven := by omega
    have eight : 2*m-175+k-sc.eight-1 = rc.eight := by omega
    rw [six,seven,eight]
  refine ⟨v,dv,List.mem_flatMap.mpr ⟨k,List.mem_range.mpr cap,?_⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨sc.six,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨sc.seven,List.mem_range.mpr (by omega),?_⟩
  have s8 : 8-sc.six-sc.seven = sc.eight := by omega
  have small : sc.eight < 2*m-175+k := by omega
  have fit : sc.six+sc.seven ≤ 8 := by omega
  rw [s8]
  dsimp only
  rw [sm]
  simp only [fit, small, lower, and_self, if_true, rcEq]
  rfl

#print axioms choose_degree_eight_banded_mode
end Erdos23SwitchSat


