import Erdos23Dense
import IndependentCoreClipped

namespace N5Reduction

open Finset SimpleGraph Erdos23Dense
open scoped Classical

private theorem crossing_budget_91 (G : SimpleGraph V) (U : Finset V)
    (edges : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ) :
    (∑ a ∈ U, degreeOn G Uᶜ a) ≤ 65 := by
  have sw := Erdos23Dense.cut_switch G ∅ U (by simp) (by simp)
  have cut := bad (Erdos23Dense.side U)
  have eq : loss G (Erdos23Dense.side U) univ + 2*(∑ a ∈ U, G.degree a) =
      2*G.edgeFinset.card + 2*mass G U := by
    simpa [degreeOn] using sw
  have parts := sum_congr (s₁ := U) rfl (fun a _ => degreeOn_parts G U a)
  rw [sum_add_distrib] at parts
  change mass G U + (∑ a ∈ U, degreeOn G Uᶜ a) = _ at parts
  omega

private theorem neighbor_count_le_degrees (G : SimpleGraph V) (A B : Finset V) :
    (∑ a ∈ A, (B.filter (G.Adj a)).card) ≤ ∑ b ∈ B, G.degree b := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [← card_filter,← G.card_neighborFinset_eq_degree]
  apply card_le_card
  intro a ha
  exact (G.mem_neighborFinset b a).mpr (mem_filter.mp ha).2.symm

/-- A dense neighborhood in every remaining 91-edge obstruction. -/
theorem high_pivot_mass_91 (G : SimpleGraph V) (edges : G.edgeFinset.card = 91)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 5 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (nine : ∃ a, G.degree a = 9) :
    ∃ v, 8 ≤ G.degree v ∧ 57 ≤ ∑ a ∈ G.neighborFinset v, G.degree a := by
  let F (d : ℕ) := univ.filter (fun a => G.degree a = d)
  let B := univ.filter (fun a => 8 ≤ G.degree a)
  let H (v : V) := ∑ a ∈ G.neighborFinset v, G.degree a
  let n (d : ℕ) (v : V) := ((F d).filter (G.Adj v)).card
  let Q (d : ℕ) := ∑ v ∈ B, n d v
  have neighborhood (d : ℕ) (v : V) :
      (F d).filter (G.Adj v) = (G.neighborFinset v).filter (fun a => G.degree a = d) := by
    ext a
    simp [F, and_comm]
  have near (d : ℕ) (v : V) : n d v ≤ (F d).card :=
    card_le_card (filter_subset ..)
  by_cases limited : 6*(F 5).card+2*(F 6).card ≤ 9
  · obtain ⟨v,dv⟩ := nine
    have point (a : V) :
        7 ≤ G.degree a + 2*(if G.degree a = 5 then 1 else 0) +
          (if G.degree a = 6 then 1 else 0) := by
      have lo := minimum a
      by_cases five : G.degree a = 5
      · simp [five]
      · by_cases six : G.degree a = 6 <;> simp [five,six] <;> omega
    have h := sum_le_sum (s := G.neighborFinset v) (fun a _ => point a)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,G.card_neighborFinset_eq_degree,dv,
      sum_add_distrib,← mul_sum,← card_filter,← neighborhood] at h
    change 9*7 ≤ H v+2*n 5 v+n 6 v at h
    have a := near 5 v
    have b := near 6 v
    refine ⟨v,by omega,?_⟩
    change 57 ≤ H v
    omega
  · by_contra! no
    have high (v : V) (hv : v ∈ B) : 8 ≤ G.degree v := (mem_filter.mp hv).2
    have atMost (v : V) (hv : v ∈ B) : H v ≤ 56 := by
      have h : H v < 57 := no v (high v hv)
      omega
    have totalPoint (v : V) :
        7+(if G.degree v=8 then 1 else 0)+2*(if G.degree v=9 then 1 else 0) =
        G.degree v+2*(if G.degree v=5 then 1 else 0)+(if G.degree v=6 then 1 else 0) := by
      have lo := minimum v
      have hi := maximum v
      interval_cases G.degree v <;> decide
    have excess := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => totalPoint v)
    simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,
      G.sum_degrees_eq_twice_card_edges,edges] at excess
    change 25*7+(F 8).card+2*(F 9).card = 2*91+2*(F 5).card+(F 6).card at excess
    have highInc (d : ℕ) (hd : 8 ≤ d) : B.filter (fun a => G.degree a=d) = F d := by
      ext a
      simp only [F,B,mem_filter,mem_univ,true_and]
      exact ⟨And.right, fun eq => ⟨by omega,eq⟩⟩
    have highPoint (v : V) (hv : v ∈ B) :
        8*G.degree v = 56+8*(if G.degree v=8 then 1 else 0)+
          16*(if G.degree v=9 then 1 else 0) := by
      have lo := high v hv
      have hi := maximum v
      interval_cases G.degree v <;> decide
    have totalHigh := sum_congr (s₁ := B) rfl highPoint
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← card_filter,
      highInc 8 (by decide),highInc 9 (by decide)] at totalHigh
    have boundAt (v : V) (hv : v ∈ B) :
        8*G.degree v ≤ 56+3*n 5 v+2*n 6 v+n 7 v := by
      have point (a : V) :
          8 ≤ G.degree a+3*(if G.degree a=5 then 1 else 0)+
            2*(if G.degree a=6 then 1 else 0)+(if G.degree a=7 then 1 else 0) := by
        have lo := minimum a
        have hi := maximum a
        interval_cases G.degree a <;> decide
      have h := sum_le_sum (s := G.neighborFinset v) (fun a _ => point a)
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,G.card_neighborFinset_eq_degree,
        sum_add_distrib,← mul_sum,← card_filter,← neighborhood] at h
      have h' := atMost v hv
      change G.degree v*8 ≤ H v+3*n 5 v+2*n 6 v+n 7 v at h
      omega
    have full := sum_le_sum (s := B) boundAt
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at full
    change 8*(∑ a ∈ B, G.degree a) ≤ B.card*56+3*Q 5+2*Q 6+Q 7 at full
    have lowInc (d : ℕ) : Q d ≤ d*(F d).card := by
      have h := neighbor_count_le_degrees G B (F d)
      have eq (a : V) (ha : a ∈ F d) : G.degree a=d := (mem_filter.mp ha).2
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] at h
      exact h
    have outside : Bᶜ = univ.filter (fun a => G.degree a < 8) := by
      ext a
      simp [B]
    have crossAt (v : V) : n 5 v+n 6 v+n 7 v ≤ degreeOn G Bᶜ v := by
      rw [outside,degreeOn,sum_filter]
      simp only [n,F,card_filter,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro a _
      have lo := minimum a
      have hi := maximum a
      by_cases adj : G.Adj v a <;> interval_cases G.degree a <;> simp [w,adj]
    have cross := sum_le_sum (s := B) (fun v _ => crossAt v)
    simp only [sum_add_distrib] at cross
    change Q 5+Q 6+Q 7 ≤ ∑ a ∈ B, degreeOn G Bᶜ a at cross
    have cb := crossing_budget_91 G B edges bad
    have e5 := lowInc 5
    have e6 := lowInc 6
    omega

#print axioms high_pivot_mass_91
end N5Reduction


