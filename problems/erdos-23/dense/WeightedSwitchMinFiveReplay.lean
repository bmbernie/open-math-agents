import WeightedSwitchMinFiveSelect
import WeightedSwitchBoxes

/-! Evaluate the certified rows on a graph with an eight-vertex independent neighborhood. -/
namespace Erdos23SwitchSat.MinFive

open Finset SimpleGraph N5Reduction
open scoped Classical

noncomputable def graphPoint (G : SimpleGraph V) (S R : Finset V) (i : Fin 14) : ℤ :=
  ∑ a ∈ R, profilePoint (G.degree a) (degreeOn G S a) i

noncomputable def countGain (G : SimpleGraph V) (S R : Finset V) (t : ℕ) : ℕ :=
  (R.filter (fun a => 2*degreeOn G S a < G.degree a ∧ t ≤ G.degree a-2*degreeOn G S a)).card

theorem graphPoint_nonneg (G : SimpleGraph V) (S R : Finset V) (i : Fin 14) :
    0 ≤ graphPoint G S R i := by
  apply sum_nonneg
  intro a _
  unfold profilePoint
  split_ifs <;> decide

private theorem local_rows_nat (d x : ℕ) (dl : 5 ≤ d) (dh : d ≤ 8) (xl : 1 ≤ x) (xh : x ≤ 8) :
    let p := profilePoint d x
    (∀ i : Fin 4, (capacityRow i 0).eval p ≤ if d = i.val+5 then 1 else 0) ∧
    (crossingLowerRow 0).eval p+crossingBase d ≤ x ∧
    (crossingUpperRow 0).eval p+x ≤ 8 ∧
    (mixedRow 0).eval p+mixedBase d = (x*(d+2-2*x) : ℕ) ∧
    ∀ t : Fin 11, 1 ≤ t.val → (countRow t.val 0).eval p = classifyGain d x t.val :=
  local_rows ⟨d,by omega⟩ ⟨x,by omega⟩ ⟨dl,xl⟩

theorem counts_row_eval (G : SimpleGraph V) (S R : Finset V)
    (minimum : ∀ a ∈ R, 5 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 8)
    (positive : ∀ a ∈ R, 1 ≤ degreeOn G S a) (t cap : ℕ) (tlo : 1 ≤ t) (thi : t ≤ 10) :
    (countRow t cap).eval (graphPoint G S R) = (countGain G S R t : ℤ) := by
  change (countRow t 0).eval (graphPoint G S R) = _
  unfold graphPoint
  rw [eval_sum,countGain,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  have dx := degreeOn_parts G S a
  have hi := maximum a ha
  have facts := local_rows_nat (G.degree a) (degreeOn G S a) (minimum a ha) hi (positive a ha) (by omega)
  rw [facts.2.2.2.2 ⟨t,by omega⟩ tlo]
  change classifyGain (G.degree a) (degreeOn G S a) t = _
  unfold classifyGain
  split <;> rfl

private theorem base_sums (G : SimpleGraph V) (R : Finset V)
    (minimum : ∀ a ∈ R, 5 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 8) :
    let C := degreeCounts G R
    (∑ a ∈ R, crossingBase (G.degree a)) =
        3*(C.five : ℤ)+3*C.six+4*C.seven+4*C.eight ∧
    (∑ a ∈ R, mixedBase (G.degree a)) =
        3*(C.five : ℤ)+6*C.six+4*C.seven+8*C.eight := by
  let C := degreeCounts G R
  have vertexEq (u : V) (hu : u ∈ R) :
      crossingBase (G.degree u) =
        3*(if G.degree u=5 then 1 else 0)+3*(if G.degree u=6 then 1 else 0)+
          4*(if G.degree u=7 then 1 else 0)+4*(if G.degree u=8 then 1 else 0) ∧
      mixedBase (G.degree u) =
        3*(if G.degree u=5 then 1 else 0)+6*(if G.degree u=6 then 1 else 0)+
          4*(if G.degree u=7 then 1 else 0)+8*(if G.degree u=8 then 1 else 0) := by
    have := minimum u hu
    have := maximum u hu
    rcases (show G.degree u=5 ∨ G.degree u=6 ∨ G.degree u=7 ∨ G.degree u=8 by omega)
      with h | h | h | h <;> simp [h,crossingBase,mixedBase]
  have casts (d : ℕ) :
      (∑ a ∈ R, if G.degree a=d then (1 : ℤ) else 0) = ((R.filter fun a => G.degree a=d).card : ℤ) := by
    rw [card_filter,Nat.cast_sum]
    exact sum_congr rfl (fun a _ => by split <;> rfl)
  have left := sum_congr (s₁ := R) rfl (fun a ha => (vertexEq a ha).1)
  have right := sum_congr (s₁ := R) rfl (fun a ha => (vertexEq a ha).2)
  simp only [sum_add_distrib,← mul_sum,casts] at left right
  exact ⟨left,right⟩

set_option maxHeartbeats 800000 in
theorem graph_base_rows (G : SimpleGraph V) (S R : Finset V) (H : ℕ)
    (minimum : ∀ a ∈ R, 5 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 8)
    (positive : ∀ a ∈ R, 1 ≤ degreeOn G S a)
    (Hlo : 56 ≤ H) (Hhi : H ≤ 64)
    (cross : (∑ a ∈ R, degreeOn G S a)=H-8)
    (mixed : (∑ a ∈ R, degreeOn G S a*coreMixedGain G S a) ≤ 520-7*H)
    (single : ∀ a ∈ R, G.degree a < 66-H+2*degreeOn G S a) :
    ∀ row ∈ baseRows ⟨H,degreeCounts G R⟩, row.holds (graphPoint G S R) := by
  let C := degreeCounts G R
  let p (a : V) := profilePoint (G.degree a) (degreeOn G S a)
  let x := degreeOn G S
  have atPoint (a : V) (ha : a ∈ R) :=
    local_rows_nat (G.degree a) (x a) (minimum a ha) (maximum a ha) (positive a ha)
      (by have h := degreeOn_parts G S a; change x a+_=_ at h; have := maximum a ha; omega)
  have group (i : Fin 4) : (capacityRow i 0).eval (graphPoint G S R) ≤
      ((R.filter fun a => G.degree a=i.val+5).card : ℤ) := by
    unfold graphPoint
    rw [eval_sum,card_filter,Nat.cast_sum]
    apply sum_le_sum
    intro a ha
    have h := (atPoint a ha).1 i
    by_cases eq : G.degree a=i.val+5 <;> simpa [eq,x] using h
  have H₀ : 8 ≤ H := by omega
  have castCross : (∑ a ∈ R, (x a : ℤ)) = (H : ℤ)-8 := by
    rw [← Nat.cast_sum,cross,Int.ofNat_sub H₀]
    rfl
  have crossLo := sum_le_sum (s := R) (fun a ha => (atPoint a ha).2.1)
  have crossHi := sum_le_sum (s := R) (fun a ha => (atPoint a ha).2.2.1)
  have normMix (a : V) (ha : a ∈ R) :
      (mixedRow 0).eval (p a)+mixedBase (G.degree a) = (x a*coreMixedGain G S a : ℕ) := by
    have eq := (atPoint a ha).2.2.2.1
    have split := degreeOn_parts G S a
    have gainEq : coreMixedGain G S a = G.degree a+2-2*x a := by
      change degreeOn G Sᶜ a+2-x a = _
      change x a+degreeOn G Sᶜ a = G.degree a at split
      omega
    simpa [p,gainEq] using eq
  have mixEq := sum_congr (s₁ := R) rfl normMix
  have castMixed : (∑ a ∈ R, ((x a*coreMixedGain G S a : ℕ) : ℤ)) ≤ 520-7*(H : ℤ) := by
    have lim : 7*H ≤ 520 := by omega
    have casted : ((∑ a ∈ R, x a*coreMixedGain G S a : ℕ) : ℤ) ≤ ((520-7*H : ℕ) : ℤ) := by
      exact_mod_cast mixed
    rw [← Nat.cast_sum]
    simpa only [Int.ofNat_sub lim,Nat.cast_mul,Nat.cast_ofNat] using casted
  obtain ⟨crossBase,mixBase⟩ := base_sums G R minimum maximum
  change (∑ a ∈ R, crossingBase (G.degree a)) = 3*(C.five : ℤ)+3*C.six+4*C.seven+4*C.eight at crossBase
  change (∑ a ∈ R, mixedBase (G.degree a)) = 3*(C.five : ℤ)+6*C.six+4*C.seven+8*C.eight at mixBase
  obtain ⟨rCard,_⟩ := degree_counts G R minimum maximum
  change C.total = R.card at rCard
  have castCard : (R.card : ℤ) = C.five+C.six+C.seven+C.eight := by
    rw [← rCard]
    simp only [DegreeCounts.total,Int.natCast_add]
  simp only [sum_add_distrib,← eval_sum,sum_const,nsmul_eq_mul] at crossLo crossHi mixEq
  change (crossingLowerRow 0).eval (graphPoint G S R) + _ ≤ _ at crossLo
  change (crossingUpperRow 0).eval (graphPoint G S R) + _ ≤ _ at crossHi
  change (mixedRow 0).eval (graphPoint G S R) + _ = _ at mixEq
  rw [crossBase,castCross] at crossLo
  rw [castCard,castCross] at crossHi
  rw [mixBase] at mixEq
  intro row h
  simp only [baseRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group 0
  · exact group 1
  · exact group 2
  · exact group 3
  · change (crossingLowerRow 0).eval (graphPoint G S R) ≤ (H : ℤ)-8-(3*(C.five : ℤ)+3*C.six+4*C.seven+4*C.eight)
    omega
  · change (crossingUpperRow 0).eval (graphPoint G S R) ≤ 8*((C.five : ℤ)+C.six+C.seven+C.eight)-((H : ℤ)-8)
    omega
  · change (mixedRow 0).eval (graphPoint G S R) ≤ 520-7*(H : ℤ)-(3*(C.five : ℤ)+6*C.six+4*C.seven+8*C.eight)
    omega
  · rw [LinearRow.holds,counts_row_eval G S R minimum maximum positive _ _ (by omega) (by omega)]
    change (countGain G S R (66-H) : ℤ) ≤ 0
    have none : countGain G S R (66-H) = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨inside,lo,gain⟩ := mem_filter.mp ha
      have upper := single a inside
      omega
    simp [none]

end Erdos23SwitchSat.MinFive





