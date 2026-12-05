import IndependentCoreRows

/-! The degree capacity of a complementary core gives a cut in the dense case. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem independentCore_capacity (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    (degreeBound : ∀ x, G.degree x ≤ cap) :
    (∑ x ∈ S, (coreProfile G Sᶜ x).card) + total (w G) Sᶜ ≤ Sᶜ.card * cap := by
  have h := sum_le_sum (s := Sᶜ) fun y hy =>
    (coreProfile_capacity G S hy).le.trans (degreeBound y)
  rw [sum_add_distrib] at h
  have count :
      (∑ y ∈ Sᶜ, ∑ x ∈ S, if y ∈ coreProfile G Sᶜ x then (1 : ℕ) else 0) =
        ∑ x ∈ S, (coreProfile G Sᶜ x).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [coreProfile, card_filter]
    apply sum_congr rfl
    intro y hy
    simp [hy]
  rw [count, sum_const, nsmul_eq_mul] at h
  exact h

set_option maxHeartbeats 500000 in
/-- The independent-set partition suffices when the core has limited degree capacity. -/
theorem cut_of_independent_capacity (G : SimpleGraph V) (S : Finset V) (cap : ℕ)
    (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (degreeBound : ∀ x, G.degree x ≤ cap)
    (limited : Sᶜ.card * cap ≤ G.edgeFinset.card + 25) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  have h := (independentCore_capacity G S cap degreeBound).trans limited
  have count := coreProfile_edge_count G S independent
  have small : total (w G) Sᶜ ≤ 50 := by omega
  let c : Col := fun _ => 0
  obtain ⟨f, _, hf⟩ :=
    exists_loss_extend_independent G S Sᶜ disjoint_compl_right independent c
  refine ⟨f, ?_⟩
  rw [union_compl] at hf
  rw [hf]
  simpa [c, loss, total, mono, colorDegree] using small

/-- A degree-nine graph with at least 92 edges and a twelve-vertex independent set admits the cut. -/
theorem cut_of_independent_twelve_high (G : SimpleGraph V) (S : Finset V)
    (size : 12 ≤ S.card) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (degreeBound : ∀ x, G.degree x ≤ 9) (edges : 92 ≤ G.edgeFinset.card) :
    ∃ c : Col, loss G c univ ≤ 50 := by
  apply cut_of_independent_capacity G S 9 independent degreeBound
  have sizeT : Sᶜ.card ≤ 13 := by
    rw [card_compl, Fintype.card_fin]
    omega
  omega

end N5Reduction
