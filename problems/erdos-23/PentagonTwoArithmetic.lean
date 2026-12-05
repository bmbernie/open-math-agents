import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! Bound the cost of adding two exceptional vertices to a pentagon partition. -/

namespace Erdos23PentagonTwo

open Finset

abbrev Row := Fin 5 → ℕ

def through (p : ℕ → Bool) (n : ℕ) : Bool := (List.range (n + 1)).all p

theorem through_at {p : ℕ → Bool} {n x : ℕ} (h : through p n = true) (hx : x ≤ n) :
    p x = true :=
  List.all_eq_true.mp h x (List.mem_range.mpr (Nat.lt_succ_of_le hx))

def red (t : Row) (i : Fin 5) : ℕ := t i + t (i + 1) + t (i + 3)
def blue (t : Row) (i : Fin 5) : ℕ := t (i + 2) + t (i + 4)
def cost (t : Row) (i : Fin 5) : ℕ := min (red t i) (blue t i)

theorem red_add_blue (t : Row) (i : Fin 5) : red t i + blue t i = ∑ j, t j := by
  rw [Fin.sum_univ_five]
  fin_cases i <;> simp [red, blue, Fin.reduceAdd] <;> omega

theorem cost_le_cap (t : Row) (i : Fin 5) (e : ℕ) (h : (∑ j, t j) + e ≤ 11) :
    cost t i ≤ (11 - e) / 2 := by
  have hr := min_le_left (red t i) (blue t i)
  have hb := min_le_right (red t i) (blue t i)
  have ht := red_add_blue t i
  unfold cost
  omega

def good (a t u : Row) (e : ℕ) : Prop :=
  ∃ i, a i * a (i + 1) + cost t i + cost u i + e ≤
    25 + max (t i * t (i + 1)) (u i * u (i + 1))

abbrev Bounds := Bool → Row

def corners (l u : Bounds) (b : Bool) (i : Fin 5) : ℕ := u b i - l b i

def split (l u : Bounds) : Bool × Fin 5 :=
  ((List.finRange 5).map (false, ·) ++ (List.finRange 5).map (true, ·)).foldl
    (fun (b, i) (c, j) => if corners l u b i < corners l u c j then (c, j) else (b, i))
    (false, 0)

def changeBound (l : Bounds) (b : Bool) (i : Fin 5) (x : ℕ) : Bounds :=
  Function.update l b (Function.update (l b) i x)

def goodBox (a : Row) (e : ℕ) (l u : Bounds) : Bool :=
  decide (∃ i : Fin 5, a i * a (i + 1) +
    min (cost (u false) i) ((11 - e) / 2) +
    min (cost (u true) i) ((11 - e) / 2) + e ≤
    25 + max (l false i * l false (i + 1)) (l true i * l true (i + 1)))

def prune (a : Row) (e : ℕ) (l : Bounds) : Bool :=
  decide ((∑ i, l false i) + e > 11 ∨ (∑ i, l true i) + e > 11 ∨
    (e = 1 ∧ ∃ i, a i < l false i + l true i))

def check (a : Row) (e : ℕ) (l u : Bounds) : ℕ → Bool
  | 0 => prune a e l || goodBox a e l u
  | n + 1 =>
    prune a e l || goodBox a e l u ||
      let (b, i) := split l u
      let m := (l b i + u b i) / 2
      check a e l (changeBound u b i m) n &&
      check a e (changeBound l b i (m + 1)) u n

theorem valid_box {a : Row} {e : ℕ} {l u x : Bounds}
    (h : goodBox a e l u = true) (hl : ∀ b, l b ≤ x b) (hu : ∀ b, x b ≤ u b)
    (hdegree : ∀ b, (∑ i, x b i) + e ≤ 11) : good a (x false) (x true) e := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  have left (b : Bool) : cost (x b) i ≤ min (cost (u b) i) ((11 - e) / 2) := by
    refine le_min ?_ (cost_le_cap (x b) i e (hdegree b))
    exact min_le_min (Nat.add_le_add (Nat.add_le_add (hu b i) (hu b (i + 1)))
      (hu b (i + 3))) (Nat.add_le_add (hu b (i + 2)) (hu b (i + 4)))
  have right (b : Bool) : l b i * l b (i + 1) ≤ x b i * x b (i + 1) :=
    Nat.mul_le_mul (hl b i) (hl b (i + 1))
  refine ⟨i, ?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (left false) _)
    (left true)) e).trans (hi.trans (Nat.add_le_add_left (max_le_max (right false) (right true)) 25))

theorem prune_false {a : Row} {e : ℕ} {l x : Bounds}
    (hl : ∀ b, l b ≤ x b) (hdegree : ∀ b, (∑ i, x b i) + e ≤ 11)
    (hdisj : e = 1 → ∀ i, x false i + x true i ≤ a i) : prune a e l = false := by
  simp only [prune, decide_eq_false_iff_not, not_or, not_lt, not_and, not_exists]
  refine ⟨?_, ?_, ?_⟩
  · exact (Nat.add_le_add_right (sum_le_sum fun i _ => hl false i) e).trans (hdegree false)
  · exact (Nat.add_le_add_right (sum_le_sum fun i _ => hl true i) e).trans (hdegree true)
  · intro he i
    exact (Nat.add_le_add (hl false i) (hl true i)).trans (hdisj he i)

theorem sound (a : Row) (e : ℕ) (x : Bounds) (fuel : ℕ) :
    ∀ l u, check a e l u fuel = true → (∀ b, l b ≤ x b) → (∀ b, x b ≤ u b) →
      (∀ b, (∑ i, x b i) + e ≤ 11) → (e = 1 → ∀ i, x false i + x true i ≤ a i) →
      good a (x false) (x true) e := by
  induction fuel with
  | zero =>
    intro l u h hl hu hd hj
    simp only [check, prune_false hl hd hj, Bool.false_or] at h
    exact valid_box h hl hu hd
  | succ fuel ih =>
    intro l u h hl hu hd hj
    simp only [check, prune_false hl hd hj, Bool.false_or] at h
    by_cases hg : goodBox a e l u = true
    · exact valid_box hg hl hu hd
    · have hg' : goodBox a e l u = false := Bool.eq_false_of_not_eq_true hg
      simp only [hg', Bool.false_or] at h
      generalize hs : split l u = s at h
      obtain ⟨b, i⟩ := s
      let m := (l b i + u b i) / 2
      change (check a e l (changeBound u b i m) fuel &&
        check a e (changeBound l b i (m + 1)) u fuel) = true at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      by_cases ht : x b i ≤ m
      · refine ih l (changeBound u b i m) h1 hl ?_ hd hj
        intro c j
        by_cases hbc : c = b
        · subst c
          by_cases hij : j = i
          · simpa [changeBound, hij] using ht
          · simpa [changeBound, Function.update_of_ne hij] using hu b j
        · simpa [changeBound, Function.update_of_ne hbc] using hu c j
      · refine ih (changeBound l b i (m + 1)) u h2 ?_ hu hd hj
        intro c j
        by_cases hbc : c = b
        · subst c
          by_cases hij : j = i
          · have hh : m + 1 ≤ x b i := by omega
            simpa [changeBound, hij] using hh
          · simpa [changeBound, Function.update_of_ne hij] using hl b j
        · simpa [changeBound, Function.update_of_ne hbc] using hl c j

theorem good_of_cheap {a t u : Row} {e : ℕ} (he : e ≤ 1)
    (ht : (∑ j, t j) + e ≤ 11) (hu : (∑ j, u j) + e ≤ 11)
    {i : Fin 5} (h : a i * a (i + 1) ≤ 14) : good a t u e := by
  have ht' := cost_le_cap t i e ht
  have hu' := cost_le_cap u i e hu
  exact ⟨i, by omega⟩

def expensive (a : Row) : Bool := decide (∀ i, 14 < a i * a (i + 1))

theorem good_of_not_expensive {a t u : Row} {e : ℕ} (he : e ≤ 1)
    (ht : (∑ j, t j) + e ≤ 11) (hu : (∑ j, u j) + e ≤ 11)
    (h : expensive a = false) : good a t u e := by
  simp only [expensive, decide_eq_false_iff_not, not_forall, not_lt] at h
  obtain ⟨i, hi⟩ := h
  exact good_of_cheap he ht hu hi

def checkRow (a : Row) (e : ℕ) : Bool :=
  check a e (fun _ _ => 0) (fun _ => a) 30

theorem good_of_checkRow {a t u : Row} {e : ℕ} (ht : t ≤ a) (hu : u ≤ a)
    (hdt : (∑ j, t j) + e ≤ 11) (hdu : (∑ j, u j) + e ≤ 11)
    (hex : e = 1 → ∀ i, t i + u i ≤ a i)
    (h : checkRow a e = true) : good a t u e := by
  let x : Bounds := fun b => if b then u else t
  have hh : ∀ b, x b ≤ a := by intro b; cases b <;> assumption
  have hd : ∀ b, (∑ i, x b i) + e ≤ 11 := by intro b; cases b <;> assumption
  exact sound a e x 30 _ _ h (fun _ _ => Nat.zero_le _) hh hd hex

abbrev VectorBounds := Vector ℕ 5 × Vector ℕ 5

def VectorBounds.view (u : VectorBounds) : Bounds :=
  fun b i => if b then u.2.get i else u.1.get i

def VectorBounds.update (u : VectorBounds) (b : Bool) (i : Fin 5) (x : ℕ) : VectorBounds :=
  if b then (u.1, u.2.set i.val x i.isLt) else (u.1.set i.val x i.isLt, u.2)

theorem VectorBounds.view_update (u : VectorBounds) (b : Bool) (i : Fin 5) (x : ℕ) :
    (u.update b i x).view = changeBound u.view b i x := by
  funext c j
  have hs (v : Vector ℕ 5) :
      (v.set i.val x i.isLt).get j = Function.update v.get i x j := by
    by_cases h : i = j
    · subst j
      change (v.set i.val x i.isLt)[i.val] = Function.update v.get i x i
      rw [Vector.getElem_set_self, Function.update_self]
    · have hv : i.val ≠ j.val := fun hh => h (Fin.ext hh)
      have hj : j ≠ i := fun hh => h hh.symm
      change (v.set i.val x i.isLt)[j.val] = Function.update v.get i x j
      rw [Vector.getElem_set_ne i.isLt j.isLt hv, Function.update_of_ne hj]
      rfl
  cases b <;> cases c <;> simp [VectorBounds.update, VectorBounds.view, changeBound, hs] <;> rfl

/-- Keep each interval in a fixed-size vector for kernel evaluation. -/
def checkVector (a : Row) (e : ℕ) (l u : VectorBounds) : ℕ → Bool
  | 0 => prune a e l.view || goodBox a e l.view u.view
  | n + 1 =>
    prune a e l.view || goodBox a e l.view u.view ||
      let (b, i) := split l.view u.view
      let m := (l.view b i + u.view b i) / 2
      checkVector a e l (u.update b i m) n &&
      checkVector a e (l.update b i (m + 1)) u n

theorem checkVector_split {a : Row} {e : ℕ} {l u : VectorBounds} {n : ℕ}
    {b : Bool} {i : Fin 5} (hs : split l.view u.view = (b, i))
    (left : checkVector a e l (u.update b i ((l.view b i + u.view b i) / 2)) n = true)
    (right : checkVector a e (l.update b i ((l.view b i + u.view b i) / 2 + 1)) u n = true) :
    checkVector a e l u (n + 1) = true := by
  simp [checkVector, hs, left, right]

theorem checkVector_eq (a : Row) (e : ℕ) (l u : VectorBounds) (n : ℕ) :
    checkVector a e l u n = check a e l.view u.view n := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    simp only [checkVector, check]
    generalize split l.view u.view = s
    obtain ⟨b, i⟩ := s
    dsimp only
    rw [ih, ih, VectorBounds.view_update, VectorBounds.view_update]

def checkRowVector (a : Row) (e : ℕ) : Bool :=
  let zero : Vector ℕ 5 := Vector.replicate 5 0
  let upper : Vector ℕ 5 := Vector.ofFn a
  checkVector a e (zero, zero) (upper, upper) 30

theorem checkRowVector_eq (a : Row) (e : ℕ) : checkRowVector a e = checkRow a e := by
  unfold checkRowVector checkRow
  rw [checkVector_eq]
  have lo : VectorBounds.view (Vector.replicate 5 0, Vector.replicate 5 0) =
      fun _ _ => 0 := by
    funext b i
    cases b <;> simp [VectorBounds.view, Vector.get]
  have hi : VectorBounds.view (Vector.ofFn a, Vector.ofFn a) = fun _ => a := by
    funext b i
    cases b <;> simp [VectorBounds.view, Vector.get] <;> rfl
  rw [lo, hi]

inductive BoxCertificate where
  | cut (i : Fin 5)
  | budget (b : Bool)
  | adjacent (i : Fin 5)
  | branch (b : Bool) (i : Fin 5) (left right : BoxCertificate)

def BoxCertificate.checks (a : Row) (e : ℕ) (l u : VectorBounds) : BoxCertificate → Bool
  | .cut i =>
    decide (a i * a (i + 1) +
      min (cost (u.view false) i) ((11 - e) / 2) +
      min (cost (u.view true) i) ((11 - e) / 2) + e ≤
      25 + max (l.view false i * l.view false (i + 1)) (l.view true i * l.view true (i + 1)))
  | .budget b => decide (11 < (∑ i, l.view b i) + e)
  | .adjacent i => decide (e = 1 ∧ a i < l.view false i + l.view true i)
  | .branch b i left right =>
    let m := (l.view b i + u.view b i) / 2
    left.checks a e l (u.update b i m) && right.checks a e (l.update b i (m + 1)) u

theorem BoxCertificate.check_branch {a : Row} {e : ℕ} {l u : VectorBounds}
    {b : Bool} {i : Fin 5} {left right : BoxCertificate}
    (hl : left.checks a e l (u.update b i ((l.view b i + u.view b i) / 2)) = true)
    (hr : right.checks a e (l.update b i ((l.view b i + u.view b i) / 2 + 1)) u = true) :
    (BoxCertificate.branch b i left right).checks a e l u = true := by
  simp only [BoxCertificate.checks, hl, hr, Bool.and_self]

theorem BoxCertificate.sound (a : Row) (e : ℕ) (x : Bounds) (c : BoxCertificate) :
    ∀ l u, c.checks a e l u = true → (∀ b, l.view b ≤ x b) → (∀ b, x b ≤ u.view b) →
      (∀ b, (∑ i, x b i) + e ≤ 11) → (e = 1 → ∀ i, x false i + x true i ≤ a i) →
      good a (x false) (x true) e := by
  induction c with
  | cut i =>
    intro l u h hl hu hd _
    have hr : goodBox a e l.view u.view = true :=
      decide_eq_true ⟨i, of_decide_eq_true h⟩
    exact valid_box hr hl hu hd
  | budget b =>
    intro l u h hl _ hd _
    have hbad : 11 < (∑ i, l.view b i) + e := of_decide_eq_true h
    have hle := (Nat.add_le_add_right (sum_le_sum fun i _ => hl b i) e).trans (hd b)
    exact (not_lt_of_ge hle hbad).elim
  | adjacent i =>
    intro l u h hl _ _ hj
    have hbad : e = 1 ∧ a i < l.view false i + l.view true i := of_decide_eq_true h
    have hle := (Nat.add_le_add (hl false i) (hl true i)).trans (hj hbad.1 i)
    exact (not_lt_of_ge hle hbad.2).elim
  | branch b i left right ihl ihr =>
    intro l u h hl hu hd hj
    let m := (l.view b i + u.view b i) / 2
    change (left.checks a e l (u.update b i m) &&
      right.checks a e (l.update b i (m + 1)) u) = true at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases ht : x b i ≤ m
    · refine ihl l (u.update b i m) h1 hl ?_ hd hj
      rw [VectorBounds.view_update]
      intro c j
      by_cases hc : c = b
      · subst c
        by_cases hh : j = i
        · simpa [changeBound, hh] using ht
        · simpa [changeBound, Function.update_of_ne hh] using hu b j
      · simpa [changeBound, Function.update_of_ne hc] using hu c j
    · refine ihr (l.update b i (m + 1)) u h2 ?_ hu hd hj
      rw [VectorBounds.view_update]
      intro c j
      by_cases hc : c = b
      · subst c
        by_cases hh : j = i
        · have hsucc : m + 1 ≤ x b i := by omega
          simpa [changeBound, hh] using hsucc
        · simpa [changeBound, Function.update_of_ne hh] using hl b j
      · simpa [changeBound, Function.update_of_ne hc] using hl c j

def BoxCertificate.checkRow (a : Row) (e : ℕ) (c : BoxCertificate) : Bool :=
  let zero : Vector ℕ 5 := Vector.replicate 5 0
  let upper : Vector ℕ 5 := Vector.ofFn a
  c.checks a e (zero, zero) (upper, upper)

theorem BoxCertificate.good_of_checkRow {a t u : Row} {e : ℕ} (ht : t ≤ a) (hu : u ≤ a)
    (hdt : (∑ j, t j) + e ≤ 11) (hdu : (∑ j, u j) + e ≤ 11)
    (hex : e = 1 → ∀ i, t i + u i ≤ a i)
    {c : BoxCertificate} (h : c.checkRow a e = true) : good a t u e := by
  let x : Bounds := fun b => if b then u else t
  have hd : ∀ b, (∑ i, x b i) + e ≤ 11 := by intro b; cases b <;> assumption
  apply c.sound a e x _ _ h _ _ hd hex
  · intro b i
    cases b <;> simp [VectorBounds.view, Vector.get]
  · intro b i
    cases b <;> simpa [x, VectorBounds.view, Vector.get] using (by
      first | exact ht i | exact hu i)

end Erdos23PentagonTwo
