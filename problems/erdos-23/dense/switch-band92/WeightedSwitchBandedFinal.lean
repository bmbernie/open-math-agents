import WeightedSwitchBandedProof

namespace Erdos23SwitchSat

open Finset SimpleGraph N5Reduction
open scoped Classical

/-- A single switch cannot gain more than the available budget. -/
def oneSwitchSeed (target : ℕ) (small : target ≤ 6) : GraphSeed where
  target := target
  weights := [target]
  sorted := by simp
  bounded := by
    intro w hw
    simpa only [List.mem_singleton.mp hw] using small
  excludes := by
    intro G S f tf ind bad inside gain budget
    have point := gain (0 : Fin 1)
    have sw := independentCore_cross_switch_bound G S {f (0 : Fin 1)} ind
      (by simp) (singleton_subset_iff.mpr (inside (0 : Fin 1))) bad
    simp only [sum_singleton] at sw
    change target + 2 * degreeOn G S (f (0 : Fin 1)) ≤ G.degree (f (0 : Fin 1)) at point
    omega

theorem degree_eight_banded_eliminates (m : ℕ) (dense : 92 ≤ m)
    (allCovered : ∀ mode ∈ degreeEightModes m, Nonempty (CheckedBandedMode m mode))
    (G : SimpleGraph V) (tf : G.CliqueFree 3) (edges : G.edgeFinset.card = m)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y) : False := by
  obtain ⟨v,dv,mode⟩ := choose_degree_eight_banded_mode G m edges dense bad minimum maximum
  obtain ⟨checked⟩ := allCovered _ mode
  exact checked.eliminates G tf m edges dense bad minimum maximum saturated v dv

end Erdos23SwitchSat
