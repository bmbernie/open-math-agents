import Erdos23N5Reduction

/-! Average cuts pulled back from a finite graph template. -/

namespace N5Reduction

open Finset
open scoped Classical

theorem cut_from_template {I T : Type*} [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (U : Finset V) (g : V → T)
    (related : T → T → Prop) (paint : I → T → Fin 2) (weight : ℕ)
    (oneEdge : ∀ a b, related a b → (∑ i, if paint i a = paint i b then 1 else 0) = weight)
    (hom : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → related (g u) (g v)) :
    ∃ c : Col, Fintype.card I * loss G c U ≤ weight * mass G U := by
  let color (i : I) : Col := fun u => paint i (g u)
  have sum_loss : ∑ i, loss G (color i) U = weight * mass G U := by
    simp only [loss, mass, total, mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro u hu
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v hv
    by_cases edge : G.Adj u v
    · simpa [mono, color, w, edge] using oneEdge (g u) (g v) (hom u hu v hv edge)
    · simp [mono, w, edge]
  by_contra! bad
  have over := sum_lt_sum_of_nonempty (s := (univ : Finset I)) univ_nonempty
    (fun i _ => bad (color i))
  simp only [← mul_sum, sum_loss] at over
  simp [Nat.mul_left_comm] at over

theorem loss_even (G : SimpleGraph V) (c : Col) (U : Finset V) :
    ∃ b : ℕ, loss G c U = 2 * b := by
  have symm (u v : V) : mono G c u v = mono G c v u := by
    simp [mono, w, G.adj_comm, eq_comm (a := c u)]
  have diag (u : V) : mono G c u u = 0 := by simp [mono, w]
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp [loss, total]⟩
  | insert u s fresh ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + ∑ v ∈ s, mono G c u v, ?_⟩
    change total (mono G c) (insert u s) = _
    rw [decompose _ symm diag _ (mem_insert_self u s), erase_insert fresh]
    change loss G c s + _ = _
    omega

theorem degreeOn_univ (G : SimpleGraph V) (v : V) : degreeOn G univ v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  rfl

theorem mass_univ (G : SimpleGraph V) : mass G univ = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, card_filter, mass, total, ← Finset.sum_product']
  rfl

theorem mass_erase (G : SimpleGraph V) (U : Finset V) {x : V} (hx : x ∈ U) :
    mass G U = mass G (U.erase x) + 2 * degreeOn G U x := by
  have symm (u v : V) : w G u v = w G v u := by simp [w, G.adj_comm]
  have diag (u : V) : w G u u = 0 := by simp [w]
  have removed := decompose (w G) symm diag U hx
  change mass G U = mass G (U.erase x) + 2 * degreeOn G (U.erase x) x at removed
  have split := sum_erase_add U (w G x) hx
  have degree_eq : degreeOn G (U.erase x) x = degreeOn G U x := by
    simpa [degreeOn, diag] using split
  rwa [degree_eq] at removed

end N5Reduction
