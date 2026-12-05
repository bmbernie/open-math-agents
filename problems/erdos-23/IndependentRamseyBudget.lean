import DenseEnumeration

/-! Bound the vertices that avoid an independent root set by the remaining independence budget. -/
namespace Erdos23Enumeration

open Finset
open scoped Classical

def IndependentOn {n : ℕ} (A : AdjMatrix n) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, A x y = false

def independenceRamseyBound : ℕ → ℕ
  | 0 => 0
  | p + 1 => independenceRamseyBound p + p + 2

/-- The elementary triangle-free Ramsey recursion on an induced vertex set. -/
theorem card_le_independenceRamseyBound {n : ℕ} {A : AdjMatrix n}
    (symmetric : Symmetric A) (loopless : Loopless A) (triangleFree : TriangleFree A)
    (T : Finset (Fin n)) {p : ℕ}
    (bounded : ∀ S ⊆ T, IndependentOn A S → S.card ≤ p) :
    T.card ≤ independenceRamseyBound p := by
  induction p generalizing T with
  | zero =>
    by_contra! positive
    obtain ⟨x, hx⟩ := card_pos.mp positive
    have one := bounded {x} (singleton_subset_iff.mpr hx) (by simpa [IndependentOn] using loopless x)
    simp at one
  | succ p ih =>
    classical
    by_cases nonempty : T.Nonempty
    · obtain ⟨v, hv⟩ := nonempty
      let neighbors := (T.erase v).filter fun x => A v x = true
      let distant := (T.erase v).filter fun x => A v x = false
      have near : neighbors.card ≤ p + 1 := by
        apply bounded neighbors ((filter_subset ..).trans (erase_subset _ _))
        intro x hx y hy
        have vx := (mem_filter.mp hx).2
        have vy := (mem_filter.mp hy).2
        cases edge : A x y
        · rfl
        · exact Bool.noConfusion (vy.symm.trans (triangleFree v x y vx edge))
      have away : distant.card ≤ independenceRamseyBound p := by
        apply ih distant
        intro U sub independent
        have fresh : v ∉ U := fun h => (mem_erase.mp (mem_filter.mp (sub h)).1).1 rfl
        have extend : IndependentOn A (insert v U) := by
          intro x hx y hy
          rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
          · rw [hx, hy]
            exact loopless v
          · rw [hx]
            exact (mem_filter.mp (sub hy)).2
          · rw [hy, symmetric x v]
            exact (mem_filter.mp (sub hx)).2
          · exact independent x hx y hy
        have augmented := bounded (insert v U)
          (insert_subset hv (sub.trans ((filter_subset ..).trans (erase_subset _ _)))) extend
        rw [card_insert_of_notMem fresh] at augmented
        omega
      have split : neighbors.card + distant.card = (T.erase v).card := by
        have disjoint : Disjoint neighbors distant := disjoint_left.mpr fun _ hn hd =>
          Bool.false_ne_true ((mem_filter.mp hd).2.symm.trans (mem_filter.mp hn).2)
        have union : neighbors ∪ distant = T.erase v := by
          ext x
          cases edge : A v x <;> simp [neighbors, distant, edge]
        rw [← card_union_of_disjoint disjoint, union]
      have erased := card_erase_of_mem hv
      simp only [independenceRamseyBound]
      omega
    · simp [not_nonempty_iff_eq_empty.mp nonempty, independenceRamseyBound]

/-- A vertex that avoids every root in an independent set can join that set. -/
theorem antiNeighbors_card_le {n : ℕ} {A : AdjMatrix n} {p : ℕ}
    (symmetric : Symmetric A) (loopless : Loopless A) (triangleFree : TriangleFree A)
    (bounded : ∀ S, IndependentOn A S → S.card ≤ p)
    (root : Finset (Fin n)) (independentRoot : IndependentOn A root) :
    (univ.filter fun x => x ∉ root ∧ ∀ y ∈ root, A y x = false).card ≤
      independenceRamseyBound (p - root.card) := by
  classical
  apply card_le_independenceRamseyBound symmetric loopless triangleFree
  intro S subset independentS
  have rootAvoid : Disjoint root S := disjoint_left.mpr fun _ hr hS =>
    (mem_filter.mp (subset hS)).2.1 hr
  have between (x) (hx : x ∈ root) (y) (hy : y ∈ S) : A x y = false :=
    (mem_filter.mp (subset hy)).2.2 x hx
  have both : IndependentOn A (root ∪ S) := by
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact independentRoot x hx y hy
    · exact between x hx y hy
    · exact (symmetric x y).trans (between y hy x hx)
    · exact independentS x hx y hy
  have total := bounded (root ∪ S) both
  rw [card_union_of_disjoint rootAvoid] at total
  omega

end Erdos23Enumeration
