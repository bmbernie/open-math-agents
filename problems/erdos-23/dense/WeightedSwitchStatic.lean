import WeightedSwitchRows

/-! Check RUP against a fixed tree of clauses. Each derived clause may use earlier identifiers. -/

namespace Erdos23SwitchSat

inductive ProofRule (n : ℕ)
  | initial (row : Row n)
  | derived (clause : Clause (Edge n)) (hints : List ℕ)

structure ProofEntry (n : ℕ) where
  id : ℕ
  rule : ProofRule n

def ProofEntry.clause {n : ℕ} (entry : ProofEntry n) : Clause (Edge n) :=
  match entry.rule with
  | .initial row => row.clause
  | .derived clause _ => clause

inductive ProofTree (n : ℕ)
  | bucket (entries : List (ProofEntry n))
  | split (pivot : ℕ) (left right : ProofTree n)

namespace ProofTree

variable {n : ℕ}

def entries : ProofTree n → List (ProofEntry n)
  | .bucket es => es
  | .split _ l r => l.entries++r.entries

def lookup (id : ℕ) : ProofTree n → Option (ProofEntry n)
  | .bucket es => es.find? (fun row => decide (row.id = id))
  | .split pivot l r => if id < pivot then lookup id l else lookup id r

private theorem lookup_spec (tree : ProofTree n) (id : ℕ) (e : ProofEntry n)
    (found : tree.lookup id = some e) : e ∈ tree.entries ∧ e.id = id := by
  induction tree with
  | bucket es =>
    change es.find? (fun row => decide (row.id = id)) = some e at found
    have hit : decide (e.id=id) = true :=
      List.find?_some (p := fun row : ProofEntry n => decide (row.id = id)) found
    exact ⟨List.mem_of_find?_eq_some found,of_decide_eq_true hit⟩
  | split pivot l r hl hr =>
    by_cases small : id < pivot
    · have ⟨inside,equal⟩ := hl (by simpa [lookup,small] using found)
      exact ⟨List.mem_append_left r.entries inside,equal⟩
    · have ⟨inside,equal⟩ := hr (by simpa [lookup,small] using found)
      exact ⟨List.mem_append_right l.entries inside,equal⟩

def priorClauses (tree : ProofTree n) (id wanted : ℕ) : Option (Clause (Edge n)) :=
  if wanted < id then (tree.lookup wanted).map ProofEntry.clause else none

def checkEntry (tree : ProofTree n) (gain : Fin n → ℕ) (target : ℕ) (entry : ProofEntry n) : Bool :=
  match entry.rule with
  | .initial row => row.check gain target
  | .derived clause hints => rupWith (priorClauses tree entry.id) hints clause

inductive CheckedEntries (test : ProofEntry n → Bool) : ProofTree n → Prop
  | bucket {entries} : entries.all test = true → CheckedEntries test (.bucket entries)
  | split {pivot left right} : CheckedEntries test left → CheckedEntries test right →
    CheckedEntries test (.split pivot left right)

theorem CheckedEntries.all {test : ProofEntry n → Bool} {tree : ProofTree n}
    (checked : CheckedEntries test tree) : ∀ e ∈ tree.entries, test e = true := by
  induction checked with
  | bucket hc => exact List.all_eq_true.mp hc
  | split _ _ hl hr =>
    intro entry he
    rcases List.mem_append.mp he with h | h
    · exact hl entry h
    · exact hr entry h

theorem allEntries_sound (tree : ProofTree n) (gain : Fin n → ℕ) (target : ℕ)
    (checked : ∀ entry ∈ tree.entries, tree.checkEntry gain target entry = true)
    (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) :
    ∀ entry ∈ tree.entries, satisfies A entry.clause := by
  have smaller (id : ℕ) : ∀ entry ∈ tree.entries, entry.id=id → satisfies A entry.clause := by
    induction id using Nat.strongRecOn with
    | ind id ih =>
      intro entry he eq
      obtain ⟨key,rule⟩ := entry
      change key=id at eq
      subst key
      have ok := checked ⟨id,rule⟩ he
      cases rule with
      | initial row => exact row.satisfied gain target A tri sw ok
      | derived clause hints =>
        change satisfies A clause
        apply Classical.byContradiction
        intro no
        apply rupWith_sound ok A
        · intro j c h
          by_cases small : j < id
          · change priorClauses tree id j = some c at h
            rw [priorClauses,if_pos small] at h
            cases found : tree.lookup j with
            | none => simp [found] at h
            | some e =>
              obtain ⟨inside,equal⟩ := lookup_spec tree j e found
              have changeClause : e.clause = c := by simpa [found] using h
              rw [← changeClause]
              exact ih j small e inside equal
          · simp [priorClauses,small] at h
        · exact fun l hl good => no ⟨l,hl,good⟩
  exact fun e he => smaller e.id e he rfl

def checkUnsat (tree : ProofTree n) (id : ℕ) : Bool :=
  ((tree.lookup id).map (fun e => e.clause.isEmpty)).getD false

theorem eliminates (tree : ProofTree n) (gain : Fin n → ℕ) (target : ℕ)
    (checked : ∀ entry ∈ tree.entries, tree.checkEntry gain target entry = true)
    (last : ℕ) (closed : tree.checkUnsat last = true)
    (A : Edge n → Bool)
    (tri : ∀ a b c, A (a,b) = true → A (a,c) = true → A (b,c) = true → False)
    (sw : ∀ U, (∑ a ∈ U, gain a)+1 ≤ target+2*(liveEdges A U).card) : False := by
  cases found : tree.lookup last with
  | none => simp [checkUnsat,found] at closed
  | some entry =>
    obtain ⟨inside,_⟩ := lookup_spec tree last entry found
    have empty : entry.clause = [] := by simpa [checkUnsat,found] using closed
    obtain ⟨l,hl,_⟩ := allEntries_sound tree gain target checked A tri sw entry inside
    simp [empty] at hl

end ProofTree
end Erdos23SwitchSat
