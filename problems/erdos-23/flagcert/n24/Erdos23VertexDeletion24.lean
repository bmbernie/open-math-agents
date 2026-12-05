import ThresholdCutRows
import Erdos23Dense

namespace N5Reduction

open Finset SimpleGraph Erdos23Enumeration
open scoped Classical

noncomputable def vertexDeletionMatrix (G : SimpleGraph V) (v : V) : AdjMatrix 24 :=
  fun i j => decide (G.Adj (v.succAbove i) (v.succAbove j))

private theorem map_vertexDeletion (v : V) :
    (univ : Finset (Fin 24)).map v.succAboveEmb = univ.erase v := by
  ext x
  simp only [mem_map, mem_univ, true_and, mem_erase, and_true]
  change x ∈ Set.range v.succAbove ↔ x ≠ v
  rw [Fin.range_succAbove]
  simp

private theorem vertexDeletion_edges (G : SimpleGraph V) (v : V) :
    orderedEdges (vertexDeletionMatrix G v) + 2 * G.degree v = 2 * G.edgeFinset.card := by
  have relabel :
      orderedEdges (vertexDeletionMatrix G v) = total (w G) (univ.erase v) := by
    rw [← map_vertexDeletion]
    simp only [orderedEdges, Erdos23Enumeration.degree, total, sum_map,
      Fin.succAboveEmb, Function.Embedding.coeFn_mk, vertexDeletionMatrix, w, decide_eq_true_eq]
  have count : ∑ j ∈ univ.erase v, w G v j = G.degree v := by
    rw [← Erdos23Dense.degreeOn_eq_degree]
    have add := sum_erase_add univ (w G v) (mem_univ v)
    simpa [degreeOn, w] using add
  have totalEdges := decompose (w G) (fun i j => by simp [w, G.adj_comm])
    (fun i => by simp [w]) univ (mem_univ v)
  rw [← relabel, count] at totalEdges
  exact totalEdges.symm.trans (Erdos23Dense.mass_univ G)

theorem thresholdObstruction_delete_vertex (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (v : V) (small : G.degree v ≤ 5)
    (loBound : lo + G.degree v ≤ G.edgeFinset.card)
    (hiBound : G.edgeFinset.card ≤ hi + G.degree v)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    ThresholdCutObstruction 24 lo hi 48 (vertexDeletionMatrix G v) := by
  have edges := vertexDeletion_edges G v
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_⟩
  · intro i j
    simp only [vertexDeletionMatrix, G.adj_comm (v.succAbove i) (v.succAbove j)]
  · intro i
    simp [vertexDeletionMatrix]
  · intro i j k hij hjk
    simp only [vertexDeletionMatrix, decide_eq_true_eq, decide_eq_false_iff_not] at hij hjk ⊢
    exact fun hik => tf {v.succAbove i, v.succAbove j, v.succAbove k}
      (is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)
  · intro c
    let ext : V → Bool := Function.extend v.succAbove c (fun _ => false)
    have colorAgreement (i : Fin 24) : ext (v.succAbove i) = c i :=
      Fin.succAbove_right_injective.extend_apply c (fun _ => false) i
    let color : Col := fun i => if ext i then 1 else 0
    have loss_eq :
        (loss G color (univ.erase v) : ℤ) =
          ∑ i, ∑ j, if c i = c j then adjWeight (vertexDeletionMatrix G v) 1 i j else 0 := by
      rw [← map_vertexDeletion]
      simp only [loss, total, sum_map, Nat.cast_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      change ((if color (v.succAbove i) = color (v.succAbove j) then
          w G (v.succAbove i) (v.succAbove j) else 0 : ℕ) : ℤ) = _
      unfold color
      rw [colorAgreement, colorAgreement]
      cases c i <;> cases c j <;>
        by_cases h : G.Adj (v.succAbove i) (v.succAbove j) <;>
        simp [w, adjWeight, vertexDeletionMatrix, h]
    obtain ⟨d, hd⟩ := reinsert G univ (mem_univ v) color
    rw [Erdos23Dense.degreeOn_eq_degree] at hd
    rw [← loss_eq]
    have lower := bad d
    omega

#print axioms thresholdObstruction_delete_vertex
end N5Reduction


