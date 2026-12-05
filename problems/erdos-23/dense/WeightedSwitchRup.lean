import Init.Tactics
import Init.Data.List.Lemmas

namespace Erdos23SwitchSat

abbrev Literal (α : Type) := α × Bool
abbrev Clause (α : Type) := List (Literal α)
abbrev Database (α : Type) := List (Nat × Clause α)

variable {α : Type} [DecidableEq α]

def negate (l : (Literal α)) : (Literal α) := (l.1,!l.2)

def lookup (n : Nat) : (Database α) → Option (Clause α)
  | [] => none
  | (m,c)::cs => if m = n then some c else lookup n cs

def satisfies (value : α → Bool) (clause : (Clause α)) : Prop :=
  ∃ l ∈ clause, value l.1 = l.2

def allSat (value : α → Bool) (db : (Database α)) : Prop :=
  ∀ row ∈ db, satisfies value row.2

omit [DecidableEq α] in
private theorem lookup_mem {n : Nat} {db : (Database α)} {c : (Clause α)} (h : lookup n db = some c) :
    (n,c) ∈ db := by
  induction db with
  | nil => simp [lookup] at h
  | cons r rs ih =>
    obtain ⟨m,d⟩ := r
    by_cases eq : m = n
    · subst m
      simp [lookup] at h
      simp [h]
    · simp only [lookup,if_neg eq] at h
      exact List.mem_cons_of_mem _ (ih h)

def rupWith (get : Nat → Option (Clause α)) : List Nat → List (Literal α) → Bool
  | [], _ => false
  | i::is, zeros => match get i with
    | none => false
    | some c => match c.filter (fun l => decide (l ∉ zeros)) with
      | [] => true
      | [l] => rupWith get is (negate l::zeros)
      | _ => false

def rup (db : Database α) : List Nat → List (Literal α) → Bool :=
  rupWith (fun i => lookup i db)

theorem rupWith_sound {get : Nat → Option (Clause α)} {hints : List Nat} {zeros : List (Literal α)}
    (check : rupWith get hints zeros = true) (value : α → Bool)
    (sat : ∀ {i c}, get i = some c → satisfies value c)
    (falseInputs : ∀ l ∈ zeros, value l.1 ≠ l.2) : False := by
  induction hints generalizing zeros with
  | nil => simp [rupWith] at check
  | cons i ihs ih =>
    unfold rupWith at check
    split at check
    · contradiction
    · rename_i c eq
      obtain ⟨a,ha,good⟩ := sat eq
      have left : a ∈ c.filter (fun l => decide (l ∉ zeros)) := by
        apply List.mem_filter.mpr
        refine ⟨ha,?_⟩
        simp only [decide_eq_true_eq]
        exact fun hz => falseInputs a hz good
      split at check
      · rename_i eq'
        rw [eq'] at left
        simp at left
      · rename_i l eq'
        rw [eq'] at left
        simp only [List.mem_singleton] at left
        subst a
        apply ih check
        intro b hb
        rcases List.mem_cons.mp hb with eq | hz
        · subst b
          cases l with
          | mk n bit => simp [negate,good]
        · exact falseInputs b hz
      · contradiction

theorem rup_sound {db : Database α} {hints : List Nat} {zeros : List (Literal α)}
    (check : rup db hints zeros = true) (value : α → Bool) (sat : allSat value db)
    (falseInputs : ∀ l ∈ zeros, value l.1 ≠ l.2) : False :=
  rupWith_sound check value (fun {i c} h => sat (i,c) (lookup_mem h)) falseInputs

structure Step (α : Type) where
  id : Nat
  clause : (Clause α)
  hints : List Nat

def replay (db : (Database α)) : List (Step α) → Bool
  | [] => false
  | s::ss => rup db s.hints s.clause && (s.clause.isEmpty || replay ((s.id,s.clause)::db) ss)

theorem replay_sound {db : (Database α)} {steps : List (Step α)} (checked : replay db steps = true)
    (value : α → Bool) (sat : allSat value db) : False := by
  induction steps generalizing db with
  | nil => simp [replay] at checked
  | cons s ss ih =>
    simp only [replay,Bool.and_eq_true,Bool.or_eq_true] at checked
    obtain ⟨rupOk,rest⟩ := checked
    have consequence : satisfies value s.clause := by
      classical
      apply Classical.byContradiction
      intro no
      apply rup_sound rupOk value sat
      exact fun l hl good => no ⟨l,hl,good⟩
    rcases rest with empty | more
    · rcases consequence with ⟨l,hl,_⟩
      have eq : s.clause = [] := List.isEmpty_iff.mp empty
      simp [eq] at hl
    · apply ih more
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact consequence
      · exact sat r hr

def prefixDb (db : Database α) : List (Step α) → Database α
  | [] => db
  | s::ss => prefixDb ((s.id,s.clause)::db) ss

def prefixChecks (db : Database α) : List (Step α) → Bool
  | [] => true
  | s::ss => rup db s.hints s.clause && prefixChecks ((s.id,s.clause)::db) ss

theorem prefix_sound {db : Database α} {steps : List (Step α)}
    (checked : prefixChecks db steps = true) (value : α → Bool) (sat : allSat value db) :
    allSat value (prefixDb db steps) := by
  induction steps generalizing db with
  | nil => exact sat
  | cons s ss ih =>
    simp only [prefixChecks,Bool.and_eq_true] at checked
    obtain ⟨stepOk,tailOk⟩ := checked
    have consequence : satisfies value s.clause := by
      apply Classical.byContradiction
      intro no
      exact rup_sound stepOk value sat (fun l hl good => no ⟨l,hl,good⟩)
    apply ih tailOk
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact consequence
    · exact sat r hr

end Erdos23SwitchSat
