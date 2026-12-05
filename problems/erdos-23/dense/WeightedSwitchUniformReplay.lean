import WeightedSwitchUniformLinear
import WeightedSwitchGraph

/-! Evaluate the uniform profile rows on the complementary vertices of a pivot. -/
namespace Erdos23SwitchSat.Uniform

open Finset SimpleGraph N5Reduction
open scoped Classical

noncomputable def graphPoint (G : SimpleGraph V) (S R : Finset V) (i : Fin 27) : ℤ :=
  ∑ a ∈ R, profilePoint (G.degree a) (degreeOn G S a) i

noncomputable def countGain (G : SimpleGraph V) (S R : Finset V) (t : ℕ) : ℕ :=
  (R.filter (fun a => 2*degreeOn G S a < G.degree a ∧ t ≤ G.degree a-2*degreeOn G S a)).card

theorem graphPoint_nonneg (G : SimpleGraph V) (S R : Finset V) (i : Fin 27) :
    0 ≤ graphPoint G S R i := by
  apply sum_nonneg
  intro a _
  unfold profilePoint
  split_ifs <;> decide

private theorem eval_graphPoint (G : SimpleGraph V) (S R : Finset V) (row : LinearRow) :
    row.eval (graphPoint G S R) =
      ∑ a ∈ R, row.eval (profilePoint (G.degree a) (degreeOn G S a)) :=
  eval_sum row R _

private theorem local_graph_rows (G : SimpleGraph V) (S : Finset V) (a : V)
    (minimum : 4 ≤ G.degree a) (maximum : G.degree a ≤ 9) (positive : 1 ≤ degreeOn G S a) :
    LocalRows (G.degree a) (degreeOn G S a) := by
  have split := degreeOn_parts G S a
  exact local_rows ⟨G.degree a,by omega⟩ ⟨degreeOn G S a,by omega⟩ ⟨minimum,positive⟩

theorem counts_row_eval (G : SimpleGraph V) (S R : Finset V)
    (minimum : ∀ a ∈ R, 4 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 9)
    (positive : ∀ a ∈ R, 1 ≤ degreeOn G S a) (t cap : ℕ) (tlo : 1 ≤ t) :
    (countRow t cap).eval (graphPoint G S R) = (countGain G S R t : ℤ) := by
  change (countRow t 0).eval (graphPoint G S R) = _
  rw [eval_graphPoint,countGain,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  by_cases small : t ≤ 10
  · have facts := local_graph_rows G S a (minimum a ha) (maximum a ha) (positive a ha)
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := facts
    rw [h ⟨t,by omega⟩ tlo]
    change classifyGain (G.degree a) (degreeOn G S a) t = _
    unfold classifyGain
    split <;> rfl
  · have slotBound : ∀ i : Fin 27, gainBySlot[i.val]! ≤ 7 := by decide +kernel
    have noSlot (i : Fin 27) : (countRow t 0).coefficients i = 0 := by
      change (if t ≤ gainBySlot[i.val]! then 1 else 0 : ℤ) = 0
      exact if_neg (by have := slotBound i; omega)
    have absent : ¬ (2*degreeOn G S a < G.degree a ∧ t ≤ G.degree a-2*degreeOn G S a) := by
      have := maximum a ha
      have := positive a ha
      omega
    simp [LinearRow.eval,noSlot,absent]

set_option maxHeartbeats 1300000 in
theorem graph_base_rows (G : SimpleGraph V) (S R : Finset V) (m D H : ℕ)
    (minimum : ∀ a ∈ R, 4 ≤ G.degree a) (maximum : ∀ a ∈ R, G.degree a ≤ 9)
    (positive : ∀ a ∈ R, 1 ≤ degreeOn G S a)
    (mlo : 91 ≤ m) (star : D=8 ∨ D=9) (hhi : H ≤ m-26)
    (size : R.card+D=24)
    (degrees : (∑ a ∈ R, G.degree a)+D+H=2*m)
    (cross : (∑ a ∈ R, degreeOn G S a)+D=H)
    (mixed : (∑ a ∈ R, degreeOn G S a*coreMixedGain G S a)+(D-1)*H ≤ (m-26)*D)
    (single : ∀ a ∈ R, G.degree a < m-25-H+2*degreeOn G S a) :
    ∀ row ∈ baseRows ⟨m,D,H⟩, row.holds (graphPoint G S R) := by
  let p := graphPoint G S R
  let P (a : V) := profilePoint (G.degree a) (degreeOn G S a)
  let x := degreeOn G S
  have atPoint (a : V) (ha : a ∈ R) :=
    local_graph_rows G S a (minimum a ha) (maximum a ha) (positive a ha)
  have cap (i : Fin 6) : (capacityRow i).eval p ≤ 0 := by
    rw [eval_graphPoint]
    apply sum_nonpos
    intro a ha
    exact (atPoint a ha).1 i
  have crossScored : (∑ a ∈ R, (x a : ℤ))+(D : ℤ)=H := by
    rw [← Nat.cast_sum]
    exact_mod_cast cross
  have rMass : (∑ a ∈ R, (G.degree a : ℤ))+(D : ℤ)+H=2*(m : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast degrees
  have rSize : (R.card : ℤ)+(D : ℤ)=24 := by exact_mod_cast size
  have crossLow : (crossingLowerRow 0).eval p ≤ ∑ a ∈ R, (x a : ℤ) := by
    rw [eval_graphPoint]
    exact sum_le_sum (fun a ha => (atPoint a ha).2.1)
  have crossHigh : (crossingUpperRow 0).eval p+(∑ a ∈ R, (x a : ℤ)) ≤ 0 := by
    have bound := sum_le_sum (s := R) (fun a ha => (atPoint a ha).2.2.1)
    simpa only [sum_add_distrib,← eval_graphPoint,sum_const,nsmul_eq_mul,mul_zero] using bound
  have normMix (a : V) (ha : a ∈ R) :
      (mixedRow 0).eval (P a) = (x a*coreMixedGain G S a : ℕ) := by
    have eq := (atPoint a ha).2.2.2.1
    have split := degreeOn_parts G S a
    have gainEq : coreMixedGain G S a = G.degree a+2-2*x a := by
      change degreeOn G Sᶜ a+2-x a = _
      change x a+degreeOn G Sᶜ a=G.degree a at split
      omega
    simpa [P,gainEq] using eq
  have mixEq : (mixedRow 0).eval p = ∑ a ∈ R, ((x a*coreMixedGain G S a : ℕ) : ℤ) := by
    rw [eval_graphPoint]
    exact sum_congr rfl normMix
  have mixedCast : (∑ a ∈ R, ((x a*coreMixedGain G S a : ℕ) : ℤ))+
      ((D : ℤ)-1)*(H : ℤ) ≤ ((m : ℤ)-26)*(D : ℤ) := by
    have dlo : 1 ≤ D := by omega
    have m26 : 26 ≤ m := by omega
    have casted : (((∑ a ∈ R, x a*coreMixedGain G S a)+(D-1)*H : ℕ) : ℤ) ≤
        (((m-26)*D : ℕ) : ℤ) := by exact_mod_cast mixed
    simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Int.ofNat_sub dlo,Int.ofNat_sub m26,
      Nat.cast_one,Nat.cast_ofNat] using casted
  have cardUp : (cardUpperRow 0).eval p = (R.card : ℤ) := by
    rw [eval_graphPoint,sum_congr rfl (fun a ha => (atPoint a ha).2.2.2.2.1)]
    simp
  have cardLo : (cardLowerRow 0).eval p = -(R.card : ℤ) := by
    rw [eval_graphPoint,sum_congr rfl (fun a ha => (atPoint a ha).2.2.2.2.2.1)]
    simp [sum_const,nsmul_eq_mul]
  have degreeUp : (degreeUpperRow 0).eval p = ∑ a ∈ R, (G.degree a : ℤ) := by
    rw [eval_graphPoint]
    exact sum_congr rfl (fun a ha => (atPoint a ha).2.2.2.2.2.2.1)
  have degreeLo : (degreeLowerRow 0).eval p = -(∑ a ∈ R, (G.degree a : ℤ)) := by
    rw [eval_graphPoint,← sum_neg_distrib]
    exact sum_congr rfl (fun a ha => (atPoint a ha).2.2.2.2.2.2.2.1)
  have gradeBound (i : Fin 3) :
      (gradeRow i 0).eval p*((5-i.val : ℕ) : ℤ)+(∑ a ∈ R, (G.degree a : ℤ)) ≤ (R.card : ℤ)*9 := by
    have h := sum_le_sum (s := R) (fun a ha => (atPoint a ha).2.2.2.2.2.2.2.2.1 i)
    simpa only [sum_add_distrib,← sum_mul,← eval_graphPoint,sum_const,nsmul_eq_mul] using h
  have hcalc (i : Fin 3) :
      (gradeRow i 0).eval p*((5-i.val : ℕ) : ℤ) ≤ 35 := by
    have slope := gradeBound i
    have hm : (H : ℤ) ≤ (m : ℤ)-26 := by omega
    omega
  intro row hr
  simp only [baseRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap 0
  · exact cap 1
  · exact cap 2
  · exact cap 3
  · exact cap 4
  · exact cap 5
  · change (crossingLowerRow 0).eval p ≤ (H : ℤ)-D
    omega
  · change (crossingUpperRow 0).eval p ≤ (D : ℤ)-H
    omega
  · change (mixedRow 0).eval p ≤ ((m : ℤ)-26)*D-((D : ℤ)-1)*H
    omega
  · rw [LinearRow.holds,counts_row_eval G S R minimum maximum positive _ _ (by omega)]
    change (countGain G S R (m-25-H) : ℤ) ≤ 0
    have none : countGain G S R (m-25-H)=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨inside,lo,gain⟩ := mem_filter.mp ha
      have upper := single a inside
      omega
    simp [none]
  · change (cardUpperRow 0).eval p ≤ 24-(D : ℤ)
    omega
  · change (cardLowerRow 0).eval p ≤ (D : ℤ)-24
    omega
  · change (degreeUpperRow 0).eval p ≤ 2*(m : ℤ)-D-H
    omega
  · change (degreeLowerRow 0).eval p ≤ (D : ℤ)+H-2*(m : ℤ)
    omega
  · change (gradeRow 0 0).eval p ≤ 8
    have b : (gradeRow 0 0).eval p*5 ≤ 35 := hcalc 0
    omega
  · change (gradeRow 1 0).eval p ≤ 10
    have b : (gradeRow 1 0).eval p*4 ≤ 35 := hcalc 1
    omega
  · change (gradeRow 2 0).eval p ≤ 14
    have b : (gradeRow 2 0).eval p*3 ≤ 35 := hcalc 2
    omega

end Erdos23SwitchSat.Uniform
