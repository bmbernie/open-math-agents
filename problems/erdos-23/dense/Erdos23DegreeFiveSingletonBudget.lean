import Erdos23MinimumSix91

namespace N5Reduction

open Finset SimpleGraph Erdos23Dense
open scoped Classical

/-- Degree-five pivots need enough mass in singleton neighborhood profiles. -/
theorem degree_five_singleton_budget (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : ℕ) (edges : G.edgeFinset.card = m) (enough : 23 ≤ m)
    (bad : ∀ c, 52 ≤ loss G c univ) (minimum : ∀ a, 3 ≤ G.degree a)
    (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 5) :
    let S := G.neighborFinset v
    let R := (Sᶜ : Finset V).erase v
    let H := ∑ a ∈ S, G.degree a
    302 ≤ m+4*H+∑ a ∈ R.filter (fun a => degreeOn G S a = 1), (G.degree a+2) := by
  let S := G.neighborFinset v
  let T : Finset V := Sᶜ
  let R := T.erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let Q := R.filter (fun a => x a = 1)
  let Y := R.filter (fun a => x a = 2)
  have vT : v ∈ T := by simp [T,S]
  have size : S.card = 5 := (G.card_neighborFinset_eq_degree v).trans dv
  have outside : R.card = 19 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,size]
    decide
  have xPos (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h =>
      (mem_compl.mp (mem_of_mem_erase ha)) ((G.mem_neighborFinset v a).mpr h)
    obtain ⟨b,hvb,hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset v b).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have balance : H+(∑ a ∈ R, G.degree a)+5 = 2*m := by
    have tail := sum_erase_add (s := T) (fun a => G.degree a) vT
    rw [dv] at tail
    change (∑ a ∈ R, G.degree a)+5 = ∑ a ∈ T, G.degree a at tail
    rw [add_assoc,tail]
    change (∑ a ∈ S, G.degree a)+(∑ a ∈ Sᶜ, G.degree a) = _
    rw [sum_add_sum_compl,G.sum_degrees_eq_twice_card_edges,edges]
  have point (a : V) :
      (if x a = 1 then 2*G.degree a else 0)+(if x a = 2 then G.degree a-2 else 0)+2 ≤
        G.degree a+(if x a = 1 then G.degree a+2 else 0) := by
    have low := minimum a
    by_cases one : x a = 1
    · simp [one] <;> omega
    · by_cases two : x a = 2 <;> simp [one,two] <;> omega
  have total := sum_le_sum (s := R) (fun a _ => point a)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← sum_filter,outside] at total
  have weighted : (∑ a ∈ Q, (G.degree a+2)) = (∑ a ∈ Q, G.degree a)+Q.card*2 := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [← weighted] at total
  change 2*(∑ a ∈ Q, G.degree a)+(∑ a ∈ Y, (G.degree a-2))+19*2 ≤
    (∑ a ∈ R, G.degree a)+(∑ a ∈ Q, (G.degree a+2)) at total
  have tangent := neighborhood_tangent_with_edge_count G tf m edges enough bad minimum maximum v xPos
  change 6*m+144 ≤ (m-23)*G.degree v+(10-G.degree v)*H+
    2*(∑ a ∈ Q, G.degree a)+(∑ a ∈ Y, (G.degree a-2)) at tangent
  rw [dv] at tangent
  change 302 ≤ m+4*H+(∑ a ∈ Q, (G.degree a+2))
  omega

#print axioms degree_five_singleton_budget
end N5Reduction


