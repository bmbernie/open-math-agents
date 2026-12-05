import PentagonProfiles
import FiniteTemplateCuts

/-! Average pentagon cuts and reinsert a small set of excluded vertices. -/

namespace Erdos23PentagonTemplate

open Finset N5Reduction Erdos23Enumeration
open scoped Classical

private def paint (shift vertex : Fin 5) : Fin 2 :=
  if (0x5 : ℕ).testBit (shift + vertex).val then 1 else 0

private theorem oneCut (a b : Fin 5) (edge : cycleAdjacent a b) :
    (∑ shift : Fin 5, if paint shift a = paint shift b then (1 : ℕ) else 0) = 1 := by
  revert a b
  decide +kernel

private theorem extend (G : SimpleGraph V) (excluded : Finset V) (c : Col) :
    ∃ c' : Col, 5 * loss G c' univ + mass G excludedᶜ ≤
      5 * loss G c excludedᶜ + mass G univ + 6 * ∑ v ∈ excluded, G.degree v / 2 := by
  induction excluded using Finset.induction_on generalizing c with
  | empty => exact ⟨c, by simp⟩
  | insert x s fresh ih =>
    have hx : x ∈ sᶜ := mem_compl.mpr fresh
    have degreeBound : degreeOn G sᶜ x ≤ G.degree x := by
      calc
        degreeOn G sᶜ x ≤ degreeOn G univ x := sum_le_sum_of_subset (subset_univ _)
        _ = G.degree x := degreeOn_univ G x
    have removed := mass_erase G sᶜ hx
    obtain ⟨c₁, step⟩ := reinsert G sᶜ hx c
    obtain ⟨c₂, rest⟩ := ih c₁
    refine ⟨c₂, ?_⟩
    rw [compl_insert, sum_insert fresh]
    omega

/-- Reinsert each deleted vertex at a cost controlled by half its degree. -/
theorem cut_after_deleting_degree_budget (G : SimpleGraph V) (excluded : Finset V)
    (budget : G.edgeFinset.card + 3 * ∑ v ∈ excluded, G.degree v / 2 < 5 * 26)
    (g : V → Fin 5)
    (hom : ∀ u v, u ∉ excluded → v ∉ excluded → G.Adj u v → cycleAdjacent (g u) (g v)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  obtain ⟨c, template⟩ := cut_from_template G excludedᶜ g cycleAdjacent paint 1 oneCut
    (fun u hu v hv => hom u v (mem_compl.mp hu) (mem_compl.mp hv))
  obtain ⟨c', restored⟩ := extend G excluded c
  obtain ⟨n, even⟩ := loss_even G c' univ
  simp only [Fintype.card_fin, one_mul] at template
  rw [mass_univ, even] at restored
  exact ⟨c', by omega⟩

/-- For maximum degree nine, a deleted vertex costs at most twelve in the scaled budget. -/
theorem cut_after_deleting (G : SimpleGraph V) (excluded : Finset V)
    (budget : G.edgeFinset.card + 12 * excluded.card < 5 * 26)
    (cap : ∀ v ∈ excluded, G.degree v ≤ 9) (g : V → Fin 5)
    (hom : ∀ u v, u ∉ excluded → v ∉ excluded → G.Adj u v → cycleAdjacent (g u) (g v)) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  have bound : ∑ v ∈ excluded, G.degree v / 2 ≤ 4 * excluded.card := by
    have halves (v : V) (hv : v ∈ excluded) : G.degree v / 2 ≤ 4 := by
      have := cap v hv
      omega
    simpa [Nat.mul_comm] using sum_le_sum (s := excluded) halves
  exact cut_after_deleting_degree_budget G excluded (by omega) g hom

end Erdos23PentagonTemplate
