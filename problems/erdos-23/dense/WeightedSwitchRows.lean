import WeightedSwitchRup
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Translate triangle and switch-gain inequalities into clauses for RUP replay. -/

namespace Erdos23SwitchSat

open Finset

abbrev Edge (n : ℕ) := Fin n × Fin n

def pairs {n : ℕ} (U : Finset (Fin n)) : Finset (Edge n) :=
  (U ×ˢ U).filter (fun ab => ab.1 < ab.2)

def liveEdges {n : ℕ} (A : Edge n → Bool) (U : Finset (Fin n)) : Finset (Edge n) :=
  (pairs U).filter (fun ab => A ab = true)

inductive Row (n : ℕ) where
  | triangle (a b c : Fin n)
  | switch (vertices : List (Fin n)) (chosen : List (Edge n))

def Row.clause {n : ℕ} : Row n → Clause (Edge n)
  | .triangle a b c => [((a,b),false),((a,c),false),((b,c),false)]
  | .switch _ chosen => chosen.map fun edge => (edge,true)

def Row.check {n : ℕ} (gain : Fin n → ℕ) (target : ℕ) : Row n → Bool
  | .triangle _ _ _ => true
  | .switch vertices chosen =>
    let U := vertices.toFinset
    let E := chosen.toFinset
    decide (E ⊆ pairs U ∧ target+2*((pairs U).card-E.card) ≤ ∑ i ∈ U, gain i)

theorem Row.satisfied {n : ℕ} (gain : Fin n → ℕ) (target : ℕ) (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card)
    (row : Row n) (valid : row.check gain target = true) :
    satisfies A row.clause := by
  cases row with
  | triangle a b c =>
    by_cases ab : A (a,b) = true
    · by_cases ac : A (a,c) = true
      · by_cases bc : A (b,c) = true
        · exact False.elim (tri a b c ab ac bc)
        · exact ⟨((b,c),false),by simp [Row.clause],by simp_all⟩
      · exact ⟨((a,c),false),by simp [Row.clause],by simp_all⟩
    · exact ⟨((a,b),false),by simp [Row.clause],by simp_all⟩
  | switch vertices chosen =>
    let U := vertices.toFinset
    let E := chosen.toFinset
    have ⟨sub,score⟩ : E ⊆ pairs U ∧
        target+2*((pairs U).card-E.card) ≤ ∑ i ∈ U, gain i := of_decide_eq_true valid
    apply Classical.byContradiction
    intro no
    have absent (ab : Edge n) (hab : ab ∈ E) : A ab ≠ true := by
      intro edge
      exact no ⟨(ab,true),List.mem_map.mpr ⟨ab,List.mem_toFinset.mp hab,rfl⟩,edge⟩
    have subset : liveEdges A U ⊆ pairs U \ E := by
      intro ab hab
      obtain ⟨inside,edge⟩ := mem_filter.mp hab
      exact mem_sdiff.mpr ⟨inside,fun h => absent ab h edge⟩
    have count := card_le_card subset
    rw [card_sdiff_of_subset sub] at count
    have bound := sw U
    omega

def rowsAt {n : ℕ} (start : ℕ) : List (Row n) → Database (Edge n)
  | [] => []
  | row::rows => (start,row.clause)::rowsAt (start+1) rows

theorem rowsAt_sat {n : ℕ} (gain : Fin n → ℕ) (target : ℕ) (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card)
    (start : ℕ) (rows : List (Row n))
    (valid : rows.all (Row.check gain target) = true) : allSat A (rowsAt start rows) := by
  induction rows generalizing start with
  | nil => simp [rowsAt,allSat]
  | cons row rows ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨validHead,validTail⟩ := valid
    intro clause membership
    rcases List.mem_cons.mp membership with rfl | tail
    · exact row.satisfied gain target A tri sw validHead
    · exact ih (start+1) validTail _ tail

theorem eliminates {n : ℕ} (gain : Fin n → ℕ) (target : ℕ) (rows : List (Row n))
    (steps : List (Step (Edge n))) (hc : rows.all (Row.check gain target) = true)
    (hr : replay (rowsAt 1 rows) steps = true)
    (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) : False :=
  replay_sound hr A (rowsAt_sat gain target A tri sw 1 rows hc)

theorem eliminates_from_unsat {n : ℕ} (gain : Fin n → ℕ) (target : ℕ) (rows : List (Row n))
    (hc : rows.all (Row.check gain target) = true)
    (unsat : ∀ A, allSat A (rowsAt 1 rows) → False)
    (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) : False :=
  unsat A (rowsAt_sat gain target A tri sw 1 rows hc)

end Erdos23SwitchSat
