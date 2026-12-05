import IndependentCoreOverlap
import IndependentCore27Saturated
import IndependentCore34

/-! Bounds on the complement of an independent set of eleven vertices. -/

namespace N5Reduction

open Finset
open scoped Classical

theorem independentCore_eleven_bounds (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (triangleFree : G.CliqueFree 3)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (cap : ∀ x, G.degree x ≤ 9)
    (minimum : ∀ x, 4 ≤ G.degree x) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (maximalSide : ∀ y ∈ Sᶜ, ∃ a ∈ S, G.Adj y a)
    (edgeLo : 89 ≤ G.edgeFinset.card) (edgeHi : G.edgeFinset.card ≤ 92) :
    let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
    28 ≤ e ∧ e ≤ 32 := by
  intro e
  have coreLower : 26 ≤ e := by
    have cut := independentCore_switch_bound G S ∅ independent (by simp) (by simp) bad
    simp only [sum_empty, mul_zero, add_zero] at cut
    omega
  constructor
  · by_contra! small
    have cases : e = 26 ∨ e = 27 := by omega
    rcases cases with e26 | e27
    · exact independentCore_26_impossible_through_92 G S size triangleFree independent cap minimum bad e26 edgeHi
    · exact independentCore_27_saturated_through_92 G S size triangleFree independent cap minimum bad saturated e27 edgeHi
  · have bound : 5 * G.edgeFinset.card + 17 * e ≤ 1034 :=
      (independentCore_eleven_high_bound G S size triangleFree independent cap minimum bad edgeLo).1
    by_contra! large
    have cases : e = 33 ∨ e = 34 := by omega
    rcases cases with e33 | e34
    · exact independentCore_eleven_no_33 G S size triangleFree independent cap minimum bad saturated
        maximalSide edgeLo e33
    · exact independentCore_eleven_no_34 G S size triangleFree independent cap minimum bad saturated
        maximalSide edgeLo e34

end N5Reduction
