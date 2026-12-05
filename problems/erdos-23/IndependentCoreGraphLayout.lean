import IndependentCoreCensus
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Set

/-! Transfer the sharp core statistics to a numbered profile assignment. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open Finset SimpleGraph N5Reduction.IndependentCoreSlope

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
private theorem sum_labels {n : ℕ} {S : Finset β} (label : Fin n ≃ ↥S) (f : β → ℕ) :
    (∑ i : Fin n, f (label i)) = ∑ x ∈ S, f x :=
  (label.sum_comp (fun x => f x.1)).trans (sum_coe_sort S f)

private def edgeWeight (B : SimpleGraph β) [DecidableRel B.Adj] (x y : β) : ℕ :=
  (decide (B.Adj x y)).toNat

omit [Fintype β] [DecidableEq β] in
private theorem edgeWeight_eq (B : SimpleGraph β) [DecidableRel B.Adj] (x y : β) :
    edgeWeight B x y = if B.Adj x y then 1 else 0 := by
  by_cases hadj : B.Adj x y <;> simp [edgeWeight, hadj]

omit [DecidableEq β] in
private theorem degree_eq_sum (B : SimpleGraph β) [DecidableRel B.Adj] (x : β) :
    B.degree x = ∑ y, edgeWeight B x y := by
  rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
  simp_rw [edgeWeight_eq]

omit [Fintype β] [DecidableEq β] in
private theorem edgeWeight_symm (B : SimpleGraph β) [DecidableRel B.Adj] (x y : β) :
    edgeWeight B x y = edgeWeight B y x := by simp [edgeWeight_eq, B.adj_comm x y]

def graphProfilePenalty (B : SimpleGraph β) [DecidableRel B.Adj] (I : Finset β) : ℕ :=
  ∑ v, min ((I.filter (B.Adj v)).card) ((I.filter fun x => ¬ B.Adj v x).card)

set_option maxHeartbeats 1000000 in
theorem graph_sharp_assignment {h t : ℕ} (B : SimpleGraph β) [DecidableRel B.Adj] (I : Finset β)
    (Ilabel : Fin h ≃ ↥I) (Tlabel : Fin t ≃ ↥(Iᶜ : Finset β)) (tail : AdjMatrix t)
    (tail_eq : ∀ i j, tail i j = decide (B.Adj (Tlabel i) (Tlabel j)))
    (tf : B.CliqueFree 3) (independent : ∀ i ∈ I, ∀ j ∈ I, ¬ B.Adj i j)
    (degreeBound : ∀ x, B.degree x ≤ 9)
    (sharpD : sharpCore B.edgeFinset.card (∑ x, B.degree x ^ 2))
    (sharpL : ¬ slopeInequality B.edgeFinset.card (∑ x, B.degree x ^ 2) 3 2 h
      (graphProfilePenalty B I)) :
    (B.edgeFinset.card - orderedEdges tail / 2 = ∑ i ∈ I, B.degree i) ∧
      ∃ profiles : Fin t → ℕ,
        SharpAssignment h tail B.edgeFinset.card (B.edgeFinset.card - orderedEdges tail / 2) profiles ∧
        coreSquares h tail profiles = (∑ x, B.degree x ^ 2) ∧
        (∀ j, outerDegree h tail profiles j = B.degree (Tlabel j)) ∧
        (∀ i : Fin h, ∃ x : β, innerDegree profiles i = B.degree x) ∧
        ∃ label : Fin (h + t) ≃ β, ∀ i j,
          decide (B.Adj (label i) (label j)) = attachedCore tail profiles i j := by
  let boolAdj (i : Fin h) (j : Fin t) := decide (B.Adj (Ilabel i) (Tlabel j))
  obtain ⟨perm, sorted⟩ := exists_ordered_profile_permutation boolAdj
  let left := perm.trans Ilabel
  let profiles (j : Fin t) := encodeProfile fun i : Fin h => decide (B.Adj (left i) (Tlabel j))
  let weight := edgeWeight B
  have profileBit (i : Fin h) (j : Fin t) :
      (profiles j).testBit i.val = decide (B.Adj (left i) (Tlabel j)) :=
    testBit_encodeProfile _ i
  have sideWeight (j : Fin t) :
      maskWeight h (profiles j) = ∑ y ∈ I, weight (Tlabel j) y := by
    rw [maskWeight_eq]
    simp only [profileBit]
    calc
      _ = ∑ y ∈ I, weight y (Tlabel j) := sum_labels left _
      _ = _ := sum_congr rfl fun y _ => edgeWeight_symm B y (Tlabel j)
  have tailDegree (j : Fin t) : degree tail j = ∑ y ∈ Iᶜ, weight (Tlabel j) y := by
    unfold degree
    simp_rw [tail_eq, decide_eq_true_eq]
    change (∑ i, if B.Adj (Tlabel j) (Tlabel i) then 1 else 0) = _
    simpa only [weight, edgeWeight_eq] using
      sum_labels Tlabel (fun y => if B.Adj (Tlabel j) y then 1 else 0)
  have degreesSplit (x : β) :
      (∑ y ∈ I, weight x y) + (∑ y ∈ Iᶜ, weight x y) = B.degree x :=
    (sum_add_sum_compl I (weight x)).trans (degree_eq_sum B x).symm
  have degreeI (i : Fin h) : innerDegree profiles i = B.degree (left i) := by
    unfold innerDegree
    simp only [profileBit]
    change (∑ j, weight (left i) (Tlabel j)) = _
    rw [sum_labels Tlabel, ← degreesSplit]
    have zero : ∑ y ∈ I, weight (left i) y = 0 := by
      exact sum_eq_zero fun y hy => by
        simp [weight, edgeWeight_eq, independent _ (left i).2 y hy]
    rw [zero, zero_add]
  have degreeT (j : Fin t) : outerDegree h tail profiles j = B.degree (Tlabel j) := by
    unfold outerDegree
    rw [tailDegree, sideWeight, add_comm]
    exact degreesSplit (Tlabel j)
  have squareSum : coreSquares h tail profiles = ∑ x, B.degree x ^ 2 := by
    unfold coreSquares
    simp_rw [degreeI, degreeT]
    rw [sum_labels left (fun x => B.degree x ^ 2), sum_labels Tlabel (fun x => B.degree x ^ 2),
      sum_add_sum_compl]
  have sideSum : (∑ j, maskWeight h (profiles j)) = ∑ i ∈ I, B.degree i := by
    rw [← sum_innerDegree (h := h) profiles]
    simp_rw [degreeI]
    exact sum_labels left (fun x => B.degree x)
  have eEq : 2 * B.edgeFinset.card = 2 * (∑ i ∈ I, B.degree i) + orderedEdges tail := by
    rw [← B.sum_degrees_eq_twice_card_edges, ← sum_add_sum_compl I,
      ← sum_labels Tlabel (fun y => B.degree y)]
    simp only [← degreeT, outerDegree, sum_add_distrib, sideSum, orderedEdges]
    omega
  have K_eq : B.edgeFinset.card - orderedEdges tail / 2 = ∑ i ∈ I, B.degree i := by omega
  refine ⟨K_eq, profiles, ?_, squareSum, degreeT, fun i => ⟨left i, degreeI i⟩, ?_⟩
  · refine ⟨fun j => encodeProfile_lt _, ?_, sorted, sideSum.trans K_eq.symm,
      fun j => (degreeT j).trans_le (degreeBound _), fun i => (degreeI i).trans_le (degreeBound _),
      ?_, ?_⟩
    · intro u v edge i seen
      rw [tail_eq] at edge
      rw [profileBit] at seen ⊢
      apply decide_eq_false
      intro triangle
      exact tf {(left i : β), (Tlabel u : β), (Tlabel v : β)} (is3Clique_triple_iff.mpr
        ⟨of_decide_eq_true seen, triangle, of_decide_eq_true edge⟩)
    · rw [squareSum]
      rcases sharpD with ⟨he, _, hu⟩ | ⟨he, _, hu⟩ | ⟨he, _, hu⟩
      all_goals simpa [maxCoreSquares, he] using hu
    · rw [squareSum]
      have pc (j : Fin t) : maskWeight h (profiles j) = (I.filter (B.Adj (Tlabel j))).card := by
        rw [sideWeight, card_filter]
        simp only [weight, edgeWeight_eq]
      have negPc (j : Fin t) :
          h - maskWeight h (profiles j) = (I.filter fun x => ¬ B.Adj (Tlabel j) x).card := by
        have hI : I.card = h := by
          rw [← Fintype.card_coe, ← Fintype.card_congr Ilabel, Fintype.card_fin]
        have terms := card_filter_add_card_filter_not (s := I) (B.Adj (Tlabel j))
        rw [pc]
        omega
      have po (x : β) (hx : x ∈ I) : (I.filter (B.Adj x)).card = 0 := by
        rw [card_filter]
        exact sum_eq_zero fun y hy => by simp [independent x hx y hy]
      have penalty : corePenalty h profiles = graphProfilePenalty B I := by
        let f (x : β) := min ((I.filter (B.Adj x)).card) (I.filter fun y => ¬ B.Adj x y).card
        calc
          _ = ∑ j, f (Tlabel j) := sum_congr rfl fun j _ => by
            rw [maskPenalty, negPc j, pc j]
          _ = ∑ x ∈ Iᶜ, f x := sum_labels Tlabel f
          _ = _ := by
            unfold graphProfilePenalty
            rw [← sum_add_sum_compl I f]
            have zero : ∑ x ∈ I, f x = 0 := sum_eq_zero fun x hx => by simp [f, po x hx]
            rw [zero, zero_add]
      rwa [penalty]
  · let right : Fin t ≃ {x : β // x ∉ I} :=
      Tlabel.trans (Equiv.subtypeEquivProp (by ext x; exact mem_compl))
    have rightValue (i : Fin t) : (right i : β) = Tlabel i := rfl
    let label := finSumFinEquiv.symm.trans ((Equiv.sumCongr left right).trans (Equiv.sumCompl (· ∈ I)))
    refine ⟨label, ?_⟩
    intro x y
    let split : (Fin h ⊕ Fin t) ≃ Fin (h + t) := finSumFinEquiv
    obtain ⟨x, rfl⟩ := split.surjective x
    obtain ⟨y, rfl⟩ := split.surjective y
    cases x <;> cases y
    · simp [label, split, attachedCore, independent]
    · simp [label, split, attachedCore, profileBit, rightValue]
    · simp [label, split, attachedCore, profileBit, B.adj_comm, rightValue]
    · simp [label, split, attachedCore, tail_eq, rightValue]

end Erdos23Enumeration.IndependentCoreLayout
