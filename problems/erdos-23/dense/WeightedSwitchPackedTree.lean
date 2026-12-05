import WeightedSwitchPackedRup

/-! Check a fixed tree of packed RUP records against the switch inequalities. -/
namespace Erdos23SwitchSat.Packed

open Finset

inductive Rule (n : ℕ)
  | initial (row : Row n)
  | derived (clause : Word) (trace : List Hint)

structure Entry (n : ℕ) where
  id : ℕ
  rule : Rule n

def Entry.clause {n : ℕ} (entry : Entry n) : Word :=
  match entry.rule with
  | .initial row => pack row.clause
  | .derived word _ => word

inductive Tree (n : ℕ)
  | bucket (entries : List (Entry n))
  | split (pivot : ℕ) (left right : Tree n)

namespace Tree

variable {n : ℕ}

def entries : Tree n → List (Entry n)
  | .bucket es => es
  | .split _ l r => l.entries ++ r.entries

def lookup (id : ℕ) : Tree n → Option (Entry n)
  | .bucket es => es.find? (fun row => decide (row.id=id))
  | .split pivot l r => if id < pivot then lookup id l else lookup id r

private theorem lookup_spec (tree : Tree n) (id : ℕ) (e : Entry n)
    (found : tree.lookup id = some e) : e ∈ tree.entries ∧ e.id=id := by
  induction tree with
  | bucket es =>
    change es.find? (fun row => decide (row.id=id)) = some e at found
    have hit : decide (e.id=id) = true :=
      List.find?_some (p := fun row : Entry n => decide (row.id=id)) found
    exact ⟨List.mem_of_find?_eq_some found,of_decide_eq_true hit⟩
  | split pivot l r hl hr =>
    by_cases small : id < pivot
    · have ⟨inside,equal⟩ := hl (by simpa [lookup,small] using found)
      exact ⟨List.mem_append_left r.entries inside,equal⟩
    · have ⟨inside,equal⟩ := hr (by simpa [lookup,small] using found)
      exact ⟨List.mem_append_right l.entries inside,equal⟩

def priorClauses (tree : Tree n) (id wanted : ℕ) : Option Word :=
  if wanted < id then (tree.lookup wanted).map Entry.clause else none

def checkEntry (tree : Tree n) (gain : Fin n → ℕ) (target : ℕ) (entry : Entry n) : Bool :=
  match entry.rule with
  | .initial row => row.check gain target
  | .derived clause trace => replay (priorClauses tree entry.id) clause trace

inductive CheckedEntries (test : Entry n → Bool) : Tree n → Prop
  | bucket {entries} : entries.all test = true → CheckedEntries test (.bucket entries)
  | split {pivot left right} : CheckedEntries test left → CheckedEntries test right →
    CheckedEntries test (.split pivot left right)

theorem CheckedEntries.all {test : Entry n → Bool} {tree : Tree n}
    (checked : CheckedEntries test tree) : ∀ e ∈ tree.entries, test e = true := by
  induction checked with
  | bucket hc => exact List.all_eq_true.mp hc
  | split _ _ hl hr =>
    intro e h
    rcases List.mem_append.mp h with h | h
    · exact hl e h
    · exact hr e h

theorem allEntries_sound (tree : Tree n) (gain : Fin n → ℕ) (target : ℕ)
    (checked : ∀ entry ∈ tree.entries, tree.checkEntry gain target entry = true)
    (A : Edge n → Bool) (B : ℕ → Bool) (agree : ∀ a, B (edgeKey a)=A a)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) :
    ∀ entry ∈ tree.entries, entry.clause.Sat B := by
  have smaller (id : ℕ) : ∀ entry ∈ tree.entries, entry.id=id → entry.clause.Sat B := by
    induction id using Nat.strongRecOn with
    | ind id ih =>
      intro entry he eq
      obtain ⟨key,rule⟩ := entry
      change key=id at eq
      subst key
      have ok := checked ⟨id,rule⟩ he
      cases rule with
      | initial row => exact pack_sound A B agree _ (row.satisfied gain target A tri sw ok)
      | derived clause hints =>
        change clause.Sat B
        apply Classical.byContradiction
        intro no
        apply replay_sound ok B
        · intro j c h
          by_cases small : j<id
          · change priorClauses tree id j=some c at h
            rw [priorClauses,if_pos small] at h
            cases found : tree.lookup j with
            | none => simp [found] at h
            | some e =>
              obtain ⟨inside,equal⟩ := lookup_spec tree j e found
              have changeClause : e.clause=c := by simpa [found] using h
              rw [← changeClause]
              exact ih j small e inside equal
          · simp [priorClauses,small] at h
        · exact Word.sat_of_not_falseUnder B _ no
  exact fun e he => smaller e.id e he rfl

def checkUnsat (tree : Tree n) (id : ℕ) : Bool :=
  ((tree.lookup id).map (fun e => decide (e.clause=Word.empty))).getD false

theorem eliminates (tree : Tree n) (gain : Fin n → ℕ) (target : ℕ) (size : n ≤ 16)
    (checked : ∀ entry ∈ tree.entries, tree.checkEntry gain target entry = true)
    (last : ℕ) (closed : tree.checkUnsat last = true)
    (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) : False := by
  obtain ⟨B,agree⟩ := exists_assignment size A
  cases found : tree.lookup last with
  | none => simp [checkUnsat,found] at closed
  | some entry =>
    obtain ⟨inside,_⟩ := lookup_spec tree last entry found
    have empty : entry.clause=Word.empty := by simpa [checkUnsat,found] using closed
    have sat := allEntries_sound tree gain target checked A B agree tri sw entry inside
    rw [empty] at sat
    simp [Word.Sat,Word.empty] at sat

end Tree
end Erdos23SwitchSat.Packed
