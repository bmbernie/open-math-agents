import WeightedSwitchRup

/-! Store clause identifiers in a binary trie for lookup during checked RUP replay. -/

namespace Erdos23SwitchSat

inductive ClauseIndex (α : Type)
  | empty
  | bucket (rows : Database α)
  | branch (zero one : ClauseIndex α)

namespace ClauseIndex

variable {α : Type}

private def find (id path : Nat) : ClauseIndex α → Option (Clause α)
  | .empty => none
  | .bucket rows => lookup id rows
  | .branch l r => if path % 2 = 0 then find id (path/2) l else find id (path/2) r

private def push (id : Nat) (c : Clause α) : Nat → Nat → ClauseIndex α → ClauseIndex α
  | 0, _, .bucket rows => .bucket ((id,c)::rows)
  | 0, _, _ => .bucket [(id,c)]
  | fuel+1, path, node =>
    let (l,r) := match node with
      | .branch l r => (l,r)
      | _ => (.empty,.empty)
    if path % 2 = 0 then .branch (push id c fuel (path/2) l) r
    else .branch l (push id c fuel (path/2) r)

def add (id : Nat) (c : Clause α) (index : ClauseIndex α) : ClauseIndex α :=
  push id c 13 id index

def ofDb : Database α → ClauseIndex α
  | [] => .empty
  | (id,c)::rows => (ofDb rows).add id c

def Valid (A : α → Bool) : ClauseIndex α → Prop
  | .empty => True
  | .bucket rows => allSat A rows
  | .branch l r => Valid A l ∧ Valid A r

private theorem listLookup_valid (A : α → Bool) (id : Nat) (c : Clause α) (rows : Database α)
    (hv : allSat A rows) (hc : lookup id rows = some c) : satisfies A c := by
  induction rows with
  | nil => simp [lookup] at hc
  | cons row rows ih =>
    obtain ⟨j,d⟩ := row
    by_cases eq : j = id
    · have same : d = c := by simpa [lookup,eq] using hc
      exact same ▸ hv (j,d) (by simp)
    · exact ih (fun a ha => hv a (by simp [ha])) (by simpa [lookup,eq] using hc)

private theorem find_valid (A : α → Bool) (id path : Nat) (c : Clause α) (index : ClauseIndex α)
    (hv : index.Valid A) (hc : index.find id path = some c) : satisfies A c := by
  induction index generalizing path with
  | empty => simp [find] at hc
  | bucket rows => exact listLookup_valid A id c rows hv hc
  | branch l r ihl ihr =>
    by_cases side : path % 2 = 0
    · exact ihl (path/2) hv.1 (by simpa [find,side] using hc)
    · exact ihr (path/2) hv.2 (by simpa [find,side] using hc)

private theorem push_valid (A : α → Bool) (id : Nat) (c : Clause α) (good : satisfies A c)
    (fuel path : Nat) (index : ClauseIndex α) (hi : index.Valid A) :
    (push id c fuel path index).Valid A := by
  induction fuel generalizing path index with
  | zero =>
    cases index <;> simp only [push,Valid,allSat] at hi ⊢
    all_goals
      intro row hr
      rcases List.mem_cons.mp hr with rfl | h
      · exact good
      · first | exact hi row h | cases h
  | succ fuel ih =>
    cases index <;> simp only [push,Valid] at hi ⊢ <;> split <;> simp only [Valid]
    · exact ⟨ih _ _ trivial,trivial⟩
    · exact ⟨trivial,ih _ _ trivial⟩
    · exact ⟨ih _ _ trivial,trivial⟩
    · exact ⟨trivial,ih _ _ trivial⟩
    · exact ⟨ih _ _ hi.1,hi.2⟩
    · exact ⟨hi.1,ih _ _ hi.2⟩

theorem ofDb_valid (A : α → Bool) (rows : Database α) (hv : allSat A rows) :
    (ofDb rows).Valid A := by
  induction rows with
  | nil => trivial
  | cons row rows ih =>
    obtain ⟨id,c⟩ := row
    exact push_valid A id c (hv (id,c) (by simp)) 13 id (ofDb rows)
      (ih fun a ha => hv a (by simp [ha]))

variable [DecidableEq α]

def checks (index : ClauseIndex α) : List (Step α) → Bool
  | [] => true
  | s::ss => rupWith (fun id => index.find id id) s.hints s.clause &&
    checks (index.add s.id s.clause) ss

def appendSteps (index : ClauseIndex α) : List (Step α) → ClauseIndex α
  | [] => index
  | s::ss => appendSteps (index.add s.id s.clause) ss

theorem checks_valid (A : α → Bool) (index : ClauseIndex α) (steps : List (Step α))
    (hv : index.Valid A) (hc : checks index steps = true) :
    (appendSteps index steps).Valid A := by
  induction steps generalizing index with
  | nil => exact hv
  | cons step rest ih =>
    simp only [checks,Bool.and_eq_true] at hc
    obtain ⟨current,later⟩ := hc
    have yes : satisfies A step.clause := by
      apply Classical.byContradiction
      intro no
      exact rupWith_sound current A (fun {i c} h => find_valid A i i c index hv h)
        (fun l hl h => no ⟨l,hl,h⟩)
    exact ih _ (push_valid A step.id step.clause yes 13 step.id index hv) later

def finalCheck (index : ClauseIndex α) (hints : List Nat) : Bool :=
  rupWith (fun id => index.find id id) hints []

theorem finalCheck_unsat (A : α → Bool) (index : ClauseIndex α) (hints : List Nat)
    (hv : index.Valid A) (hc : finalCheck index hints = true) : False :=
  rupWith_sound hc A (fun {i c} h => find_valid A i i c index hv h) (by simp)

end ClauseIndex
end Erdos23SwitchSat
