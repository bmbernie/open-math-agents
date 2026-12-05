import WeightedSwitchRows
import Init.Data.Nat.Bitwise.Lemmas

/-! Check ordered RUP hints using bit sets of positive and negative literals. -/
namespace Erdos23SwitchSat.Packed

structure Word where
  pos : ℕ
  neg : ℕ
deriving DecidableEq

def Word.empty : Word := ⟨0,0⟩

def Word.add (w : Word) (k : ℕ) (sign : Bool) : Word :=
  if sign then ⟨w.pos ||| (2^k),w.neg⟩ else ⟨w.pos,w.neg ||| (2^k)⟩

def Word.singleton (k : ℕ) (sign : Bool) : Word := Word.empty.add k sign

def Word.remaining (w gone : Word) : Word :=
  ⟨w.pos ^^^ (w.pos &&& gone.pos),w.neg ^^^ (w.neg &&& gone.neg)⟩

def Word.Sat (w : Word) (value : ℕ → Bool) : Prop :=
  (∃ k, w.pos.testBit k = true ∧ value k = true) ∨
    (∃ k, w.neg.testBit k = true ∧ value k = false)

def Word.FalseUnder (w : Word) (value : ℕ → Bool) : Prop :=
  (∀ k, w.pos.testBit k = true → value k = false) ∧
    (∀ k, w.neg.testBit k = true → value k = true)

private theorem Word.sat_remaining {w gone : Word} {value : ℕ → Bool}
    (sat : w.Sat value) (goneFalse : gone.FalseUnder value) :
    (w.remaining gone).Sat value := by
  rcases sat with ⟨k,bit,val⟩ | ⟨k,bit,val⟩
  · refine Or.inl ⟨k,?_,val⟩
    have goneBit : gone.pos.testBit k = false := by
      cases h : gone.pos.testBit k
      · rfl
      · have no := goneFalse.1 k h
        rw [val] at no
        cases no
    simp [Word.remaining,bit,goneBit]
  · refine Or.inr ⟨k,?_,val⟩
    have goneBit : gone.neg.testBit k = false := by
      cases h : gone.neg.testBit k
      · rfl
      · have no := goneFalse.2 k h
        rw [val] at no
        cases no
    simp [Word.remaining,bit,goneBit]

private theorem Word.singleton_value (value : ℕ → Bool) (k : ℕ) (sign : Bool)
    (sat : (Word.singleton k sign).Sat value) : value k = sign := by
  cases sign
  · rcases sat with ⟨i,hit,valid⟩ | ⟨i,hit,valid⟩
    · simp [Word.singleton,Word.add,Word.empty] at hit
    · have eq : k=i := by simpa [Word.singleton,Word.add,Word.empty,Nat.testBit_two_pow] using hit
      rwa [eq]
  · rcases sat with ⟨i,hit,valid⟩ | ⟨i,hit,valid⟩
    · have eq : k=i := by simpa [Word.singleton,Word.add,Word.empty,Nat.testBit_two_pow] using hit
      rwa [eq]
    · simp [Word.singleton,Word.add,Word.empty] at hit

private theorem Word.falseUnder_add (w : Word) (value : ℕ → Bool) (k : ℕ) (sign : Bool)
    (h : w.FalseUnder value) (v : value k = sign) : (w.add k (!sign)).FalseUnder value := by
  cases sign
  · refine ⟨?_,h.2⟩
    intro i hi
    change (w.pos ||| 2^k).testBit i = true at hi
    rw [Nat.testBit_or,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with hi | hi
    · exact h.1 i hi
    · rw [← (of_decide_eq_true hi : k=i)]
      exact v
  · refine ⟨h.1,?_⟩
    intro i hi
    change (w.neg ||| 2^k).testBit i = true at hi
    rw [Nat.testBit_or,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with hi | hi
    · exact h.2 i hi
    · rw [← (of_decide_eq_true hi : k=i)]
      exact v

private theorem Word.not_sat_empty (value : ℕ → Bool) : ¬ Word.empty.Sat value := by
  simp [Word.Sat,Word.empty]

inductive Hint where
  | conflict (row : ℕ)
  | unit (row key : ℕ) (sign : Bool)

def replay (get : ℕ → Option Word) (zero : Word) : List Hint → Bool
  | [] => false
  | .conflict i :: _ =>
    match get i with
    | none => false
    | some clause => decide (clause.remaining zero = Word.empty)
  | .unit i k sign :: rest =>
    match get i with
    | none => false
    | some clause => decide (clause.remaining zero = Word.singleton k sign) &&
      replay get (zero.add k (!sign)) rest

theorem replay_sound {get : ℕ → Option Word} {zero : Word} {hints : List Hint}
    (checked : replay get zero hints = true) (value : ℕ → Bool)
    (known : ∀ i c, get i = some c → c.Sat value) (falseInputs : zero.FalseUnder value) :
    False := by
  induction hints generalizing zero with
  | nil => simp [replay] at checked
  | cons hint hints ih =>
    cases hint with
    | conflict i =>
      cases h : get i with
      | none => simp [replay,h] at checked
      | some c =>
        have empty : c.remaining zero = Word.empty := by
          simpa [replay,h] using checked
        exact Word.not_sat_empty value (empty ▸ Word.sat_remaining (known _ _ h) falseInputs)
    | unit i k sign =>
      cases h : get i with
      | none => simp [replay,h] at checked
      | some c =>
        simp only [replay,h,Bool.and_eq_true,decide_eq_true_eq] at checked
        have one : (Word.singleton k sign).Sat value :=
          checked.1 ▸ Word.sat_remaining (known _ _ h) falseInputs
        exact ih checked.2 (Word.falseUnder_add _ _ _ _ falseInputs (Word.singleton_value _ _ _ one))

theorem Word.sat_of_not_falseUnder (value : ℕ → Bool) (w : Word)
    (no : ¬ w.Sat value) : w.FalseUnder value := by
  refine ⟨?_,?_⟩
  · intro k bit
    cases h : value k
    · rfl
    · exact (no (Or.inl ⟨k,bit,h⟩)).elim
  · intro k bit
    cases h : value k
    · exact (no (Or.inr ⟨k,bit,h⟩)).elim
    · rfl

def edgeKey {n : ℕ} (ab : Edge n) : ℕ := 16*ab.1.val+ab.2.val

theorem edgeKey_injective {n : ℕ} (size : n ≤ 16) : Function.Injective (@edgeKey n) := by
  intro a b eq
  change 16*a.1.val+a.2.val=16*b.1.val+b.2.val at eq
  have a0 := a.1.isLt
  have a1 := a.2.isLt
  have b0 := b.1.isLt
  have b1 := b.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def pack {n : ℕ} : Clause (Edge n) → Word
  | [] => Word.empty
  | l::ls => (pack ls).add (edgeKey l.1) l.2

theorem pack_sound {n : ℕ} (A : Edge n → Bool) (B : ℕ → Bool)
    (agree : ∀ a, B (edgeKey a)=A a) (clause : Clause (Edge n))
    (sat : satisfies A clause) : (pack clause).Sat B := by
  obtain ⟨l,hl,along⟩ := sat
  induction clause with
  | nil => simp at hl
  | cons l' tail ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · cases sign : l.2 with
      | false =>
        refine Or.inr ⟨edgeKey l.1,?_,(agree l.1).trans (along.trans sign)⟩
        simp [pack,Word.add,sign,Nat.testBit_two_pow_self]
      | true =>
        refine Or.inl ⟨edgeKey l.1,?_,(agree l.1).trans (along.trans sign)⟩
        simp [pack,Word.add,sign,Nat.testBit_two_pow_self]
    · have enough := ih hl
      cases sign : l'.2 with
      | false =>
        rcases enough with ⟨k,bit,run⟩ | ⟨k,bit,run⟩
        · exact Or.inl ⟨k,by simpa [pack,Word.add,sign] using bit,run⟩
        · exact Or.inr ⟨k,by simp [pack,Word.add,sign,bit],run⟩
      | true =>
        rcases enough with ⟨k,bit,run⟩ | ⟨k,bit,run⟩
        · exact Or.inl ⟨k,by simp [pack,Word.add,sign,bit],run⟩
        · exact Or.inr ⟨k,by simpa [pack,Word.add,sign] using bit,run⟩

theorem exists_assignment {n : ℕ} (size : n ≤ 16) (A : Edge n → Bool) :
    ∃ B : ℕ → Bool, ∀ a, B (edgeKey a)=A a := by
  classical
  let B (k : ℕ) := decide (∃ a : Edge n, edgeKey a=k ∧ A a=true)
  refine ⟨B,fun a => ?_⟩
  cases h : A a with
  | false =>
    have no : ¬ ∃ b : Edge n, edgeKey b=edgeKey a ∧ A b=true := by
      rintro ⟨b,eq,v⟩
      have := edgeKey_injective size eq
      subst b
      rw [h] at v
      cases v
    exact decide_eq_false no
  | true => exact decide_eq_true ⟨a,rfl,h⟩

end Erdos23SwitchSat.Packed

