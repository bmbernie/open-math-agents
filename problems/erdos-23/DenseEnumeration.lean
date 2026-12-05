import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Soundness primitives for enumeration by deletion of a minimum-degree vertex. -/

namespace Erdos23Enumeration

open Finset
open scoped BigOperators

abbrev AdjMatrix (n : ℕ) := Fin n → Fin n → Bool

def position (i j : ℕ) : ℕ :=
  max i j * (max i j - 1) / 2 + min i j

def adj (word i j : ℕ) : Bool :=
  if i = j then false else word.testBit (position i j)

def matrix (n word : ℕ) : AdjMatrix n :=
  fun i j => adj word i.val j.val

def degree {n : ℕ} (A : AdjMatrix n) (i : Fin n) : ℕ :=
  ∑ j, if A i j then 1 else 0

def orderedEdges {n : ℕ} (A : AdjMatrix n) : ℕ :=
  ∑ i, degree A i

def extend (n word neighbors : ℕ) : ℕ :=
  word ||| (neighbors <<< (n * (n - 1) / 2))

theorem adj_symm (word i j : ℕ) : adj word i j = adj word j i := by
  simp [adj, position, min_comm, max_comm, eq_comm (a := i)]

private theorem position_lt {i j n : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    position i j < n * (n - 1) / 2 := by
  let a := max i j
  let b := min i j
  have ha : a < n := max_lt hi hj
  have hb : b < a := by
    dsimp [a, b]
    omega
  have hn : 2 ≤ n := by omega
  have hA : a * (a - 1) + 2 * b < n * (n - 1) := by
    have step : a * (a - 1) + 2 * a = (a + 1) * a := by
      calc
        a * (a - 1) + 2 * a = a * ((a - 1) + 2) := by ring
        _ = (a + 1) * a := by rw [show a - 1 + 2 = a + 1 by omega, Nat.mul_comm]
    have le' : (a + 1) * a ≤ n * (n - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have aeven : 2 ∣ a * (a - 1) := by
    rcases Nat.even_or_odd a with h | h
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_left (show 2 ∣ a from ⟨k, by omega⟩) _
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  have neven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with h | h
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_left (show 2 ∣ n from ⟨k, by omega⟩) _
    · rcases h with ⟨k, hk⟩
      exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
  have h₁ := Nat.div_mul_cancel aeven
  have h₂ := Nat.div_mul_cancel neven
  change a * (a - 1) / 2 + b < n * (n - 1) / 2
  omega

theorem adj_extend_old {n word neighbors i j : ℕ} (hi : i < n) (hj : j < n) :
    adj (extend n word neighbors) i j = adj word i j := by
  by_cases hn : i = j
  · simp [adj, hn]
  · have hp := position_lt hi hj hn
    simp [adj, hn, extend, Nat.testBit_shiftLeft, not_le.mpr hp]

theorem adj_extend_last {n word neighbors i : ℕ} (hi : i < n)
    (hw : word < 2 ^ (n * (n - 1) / 2)) :
    adj (extend n word neighbors) n i = neighbors.testBit i := by
  have hn : n ≠ i := Nat.ne_of_gt hi
  have pos : position n i = n * (n - 1) / 2 + i := by
    simp [position, max_eq_left hi.le, min_eq_right hi.le]
  have hb : word.testBit (n * (n - 1) / 2 + i) = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
  simp [adj, hn, pos, extend, Nat.testBit_shiftLeft, hb]

private def encodeOn (values : List ℕ) : ℕ :=
  values.foldr (fun i w => 2 ^ i ||| w) 0

private theorem testBit_encodeOn (values : List ℕ) (i : ℕ) :
    (encodeOn values).testBit i = values.contains i := by
  induction values with
  | nil => simp [encodeOn]
  | cons v vs ih =>
    change ((2 ^ v ||| encodeOn vs).testBit i) = _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, ih, List.contains_cons]
    by_cases hv : v = i <;> simp [hv, eq_comm (a := i)]

def encodeMask (n : ℕ) (f : ℕ → Bool) : ℕ :=
  encodeOn ((List.range n).filter f)

theorem testBit_encodeMask (n i : ℕ) (f : ℕ → Bool) :
    (encodeMask n f).testBit i = (decide (i < n) && f i) := by
  rw [encodeMask, testBit_encodeOn]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter, List.mem_range]

theorem encodeMask_lt (n : ℕ) (f : ℕ → Bool) : encodeMask n f < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [testBit_encodeMask, not_lt.mpr hi]

theorem edgeLower_after_delete {n lower edges removed : ℕ}
    (hn : 2 ≤ n) (hl : lower ≤ edges) (hm : n * removed ≤ 2 * edges) :
    lower - (2 * lower) / n ≤ edges - removed := by
  let extra := edges - lower
  have heq : edges = lower + extra := by omega
  have hlo : 2 * lower < (2 * lower / n + 1) * n :=
    (Nat.div_lt_iff_lt_mul (by omega)).1 (by omega)
  have hx : 2 * extra ≤ extra * n := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left extra hn
  have hq : 2 * edges / n < (2 * lower / n + 1) + extra := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [heq, Nat.add_mul, Nat.mul_add]
    omega
  have hdeg : removed ≤ 2 * edges / n := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    simpa [Nat.mul_comm] using hm
  omega

def Symmetric {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i j, A i j = A j i

def Loopless {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i, A i i = false

def TriangleFree {n : ℕ} (A : AdjMatrix n) : Prop :=
  ∀ i j k, A i j = true → A j k = true → A i k = false

def restrictLast {n : ℕ} (A : AdjMatrix (n + 1)) : AdjMatrix n :=
  fun i j => A i.castSucc j.castSucc

def relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) : AdjMatrix n :=
  fun i j => A (e i) (e j)

theorem degree_relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) (i : Fin n) :
    degree (relabel A e) i = degree A (e i) := by
  unfold degree relabel
  exact e.sum_comp fun j => if A (e i) j then 1 else 0

theorem orderedEdges_relabel {n : ℕ} (A : AdjMatrix n) (e : Fin n ≃ Fin n) :
    orderedEdges (relabel A e) = orderedEdges A := by
  unfold orderedEdges
  simp_rw [degree_relabel]
  exact e.sum_comp (degree A)

def liftEquiv {n : ℕ} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

@[simp] theorem liftEquiv_last {n : ℕ} (e : Fin n ≃ Fin n) :
    liftEquiv e (Fin.last n) = Fin.last n := by
  simp [liftEquiv, finSuccEquivLast_last]

@[simp] theorem liftEquiv_castSucc {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n) :
    liftEquiv e i.castSucc = (e i).castSucc := by
  simp [liftEquiv, finSuccEquivLast_castSucc]

theorem orderedEdges_restrictLast {n : ℕ} (A : AdjMatrix (n + 1))
    (hs : Symmetric A) (hl : Loopless A) :
    orderedEdges A = orderedEdges (restrictLast A) + 2 * degree A (Fin.last n) := by
  unfold orderedEdges
  rw [Fin.sum_univ_castSucc]
  have across (i : Fin n) :
      degree A i.castSucc = degree (restrictLast A) i + (if A (Fin.last n) i.castSucc then 1 else 0) := by
    rw [degree, Fin.sum_univ_castSucc, hs i.castSucc (Fin.last n)]
    rfl
  simp_rw [across, sum_add_distrib]
  have endDegree : degree A (Fin.last n) = ∑ i : Fin n, if A (Fin.last n) i.castSucc then 1 else 0 := by
    rw [degree, Fin.sum_univ_castSucc, hl]
    simp
  omega

theorem even_orderedEdges {n : ℕ} (A : AdjMatrix n) (hs : Symmetric A) (hl : Loopless A) :
    2 ∣ orderedEdges A := by
  induction n with
  | zero => simp [orderedEdges]
  | succ n ih =>
    rw [orderedEdges_restrictLast A hs hl]
    exact dvd_add (ih (restrictLast A) (fun i j => hs i.castSucc j.castSucc)
      (fun i => hl i.castSucc)) (dvd_mul_right _ _)

theorem exists_relabel_min_last {n : ℕ} (A : AdjMatrix (n + 1)) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), ∀ i,
      degree (relabel A e) (Fin.last n) ≤ degree (relabel A e) i := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image (univ : Finset (Fin (n + 1))) (degree A)
    univ_nonempty
  let e := Equiv.swap (Fin.last n) x
  use e
  intro i
  rw [degree_relabel, degree_relabel]
  have h : e (Fin.last n) = x := Equiv.swap_apply_left _ _
  rw [h]
  exact hx (e i) (mem_univ _)

theorem lower_restrictLast {n lower : ℕ} (hn : 1 ≤ n) (A : AdjMatrix (n + 1))
    (hs : Symmetric A) (hl : Loopless A) (hm : 2 * lower ≤ orderedEdges A)
    (hmin : ∀ i, degree A (Fin.last n) ≤ degree A i) :
    2 * (lower - 2 * lower / (n + 1)) ≤ orderedEdges (restrictLast A) := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin (n + 1)))) (fun i _ => hmin i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  obtain ⟨edges, hE⟩ := even_orderedEdges A hs hl
  rw [hE] at hm
  change (n + 1) * degree A (Fin.last n) ≤ orderedEdges A at hsum
  rw [hE] at hsum
  have hrec := edgeLower_after_delete (n := n + 1) (lower := lower)
    (edges := edges) (removed := degree A (Fin.last n)) (by omega) (by omega) hsum
  have hdel := orderedEdges_restrictLast A hs hl
  omega

def Covers (n lower : ℕ) (masks : List ℕ) : Prop :=
  ∀ A : AdjMatrix n, Symmetric A → Loopless A → TriangleFree A →
    2 * lower ≤ orderedEdges A →
    ∃ word ∈ masks, word < 2 ^ (n * (n - 1) / 2) ∧
      ∃ e : Fin n ≃ Fin n, relabel A e = matrix n word

def Eligible (n lower word neighbors : ℕ) : Prop :=
  let A := matrix (n + 1) (extend n word neighbors)
  (∀ i j : Fin n, neighbors.testBit i.val = true → neighbors.testBit j.val = true →
    adj word i.val j.val = false) ∧
  (∀ i : Fin n, degree A (Fin.last n) ≤ degree A i.castSucc) ∧
  2 * lower ≤ orderedEdges A

theorem covers_one : Covers 1 0 [0] := by
  intro A _ hl _ _
  refine ⟨0, by simp, by decide, Equiv.refl _, ?_⟩
  funext i j
  have h : i = j := Subsingleton.elim _ _
  subst j
  simpa [relabel, matrix, adj] using hl i

theorem covers_succ {n lower : ℕ} (hn : 1 ≤ n) {previous next : List ℕ}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous)
    (hbridge : ∀ word ∈ previous, ∀ neighbors < 2 ^ n, Eligible n lower word neighbors →
      ∃ newWord ∈ next, newWord < 2 ^ ((n + 1) * n / 2) ∧
        ∃ e, relabel (matrix (n + 1) (extend n word neighbors)) e = matrix (n + 1) newWord) :
    Covers (n + 1) lower next := by
  intro A hs hl ht hm
  obtain ⟨s, hmin⟩ := exists_relabel_min_last A
  let B := relabel A s
  have bs : Symmetric B := fun i j => hs (s i) (s j)
  have bl : Loopless B := fun i => hl (s i)
  have bt : TriangleFree B := fun i j k => ht (s i) (s j) (s k)
  have bm : 2 * lower ≤ orderedEdges B := by
    simpa [B, orderedEdges_relabel] using hm
  obtain ⟨word, hwmem, hw, e, hr⟩ := hprevious (restrictLast B)
    (fun i j => bs i.castSucc j.castSucc) (fun i => bl i.castSucc)
    (fun i j k => bt i.castSucc j.castSucc k.castSucc)
    (lower_restrictLast hn B bs bl bm hmin)
  let C := relabel B (liftEquiv e)
  let neighbors := encodeMask n (fun i =>
    if h : i < n then C (Fin.last n) (Fin.castSucc ⟨i, h⟩) else false)
  have nbit (i : Fin n) : neighbors.testBit i.val = C (Fin.last n) i.castSucc := by
    change (encodeMask n _).testBit i.val = _
    rw [testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]
  have prev (i j : Fin n) : C i.castSucc j.castSucc = adj word i.val j.val := by
    have h := congrFun (congrFun hr i) j
    simpa [C, relabel, restrictLast, matrix] using h
  have hC : C = matrix (n + 1) (extend n word neighbors) := by
    funext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simpa [C, relabel, matrix, adj] using bl (Fin.last n)
      | cast j => simpa [matrix, adj_extend_last j.isLt hw] using (nbit j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have h := bs ((liftEquiv e) i.castSucc) ((liftEquiv e) (Fin.last n))
        change C i.castSucc (Fin.last n) = C (Fin.last n) i.castSucc at h
        rw [h, ← nbit]
        simp [matrix, adj_symm _ i.val n, adj_extend_last i.isLt hw]
      | cast j => simpa [matrix, adj_extend_old i.isLt j.isLt] using prev i j
  have eligible : Eligible n lower word neighbors := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hi hj
      rw [nbit] at hi hj
      rw [← prev]
      have ctf : TriangleFree C := fun a b c =>
        bt ((liftEquiv e) a) ((liftEquiv e) b) ((liftEquiv e) c)
      have cs : Symmetric C := fun a b => bs ((liftEquiv e) a) ((liftEquiv e) b)
      exact ctf i.castSucc (Fin.last n) j.castSucc ((cs _ _).trans hi) hj
    · intro i
      rw [← hC]
      change degree (relabel B (liftEquiv e)) (Fin.last n) ≤
        degree (relabel B (liftEquiv e)) i.castSucc
      simpa only [degree_relabel, liftEquiv_last, liftEquiv_castSucc, B] using
        hmin (e i).castSucc
    · rw [← hC]
      simpa [C, orderedEdges_relabel] using bm
  obtain ⟨newWord, hmem, hword, p, hrep⟩ :=
    hbridge word hwmem neighbors (encodeMask_lt _ _) eligible
  refine ⟨newWord, hmem, by simpa using hword, p.trans ((liftEquiv e).trans s), ?_⟩
  rw [← hrep, ← hC]
  funext i j
  simp only [B, C, relabel, Equiv.trans_apply]

def decodePerm (n : ℕ) (positive : 0 < n) (code : ℕ) (i : Fin n) : Fin n :=
  ⟨(code >>> (4 * i.val)) % 16 % n, Nat.mod_lt _ positive⟩

def validPerm (n : ℕ) (positive : 0 < n) (source target code : ℕ) : Prop :=
  let p := decodePerm n positive code
  (∀ i j, p i = p j → i = j) ∧
  ∀ i j, adj source (p i).val (p j).val = adj target i.val j.val

instance (n : ℕ) (positive : 0 < n) (source target code : ℕ) :
    Decidable (validPerm n positive source target code) := by
  unfold validPerm
  infer_instance

instance (n lower word neighbors : ℕ) : Decidable (Eligible n lower word neighbors) := by
  unfold Eligible
  infer_instance

def Witness := ℕ × ℕ × ℕ

private def isWitness (n source : ℕ) (positive : 0 < n)
    (next : Array ℕ) (target code : ℕ) : Prop :=
  ∃ h : target < next.size, next[target] < 2 ^ (n * (n - 1) / 2) ∧
    validPerm n positive source next[target] code

private instance (n source : ℕ) (positive : 0 < n)
    (next : Array ℕ) (target code : ℕ) :
    Decidable (isWitness n source positive next target code) := by
  unfold isWitness
  infer_instance

private def foundWitness (n source : ℕ) (next : Array ℕ) (w : Option Witness) : Prop :=
  match w with
  | none => False
  | some (_, target, code) => isWitness (n + 1) source (Nat.succ_pos n) next target code

private instance (n source : ℕ) (next : Array ℕ) (w : Option Witness) :
    Decidable (foundWitness n source next w) := by
  cases w with
  | none => exact instDecidableFalse
  | some entry =>
    rcases entry with ⟨_, target, code⟩
    unfold foundWitness
    infer_instance

def checksRow (n lower word : ℕ) (next : Array ℕ) (row : List Witness) : Prop :=
  ∀ p : Fin (2 ^ n), Eligible n lower word p.val →
    foundWitness n (extend n word p.val) next (row.find? (fun x => x.1 == p.val))

instance (n lower word : ℕ) (next : Array ℕ) (row : List Witness) :
    Decidable (checksRow n lower word next row) := by
  unfold checksRow
  infer_instance

theorem checked_row_sound {n lower word : ℕ} {next : Array ℕ} {row : List Witness}
    (valid : checksRow n lower word next row) :
    ∀ p < 2 ^ n, Eligible n lower word p →
      ∃ newWord ∈ next.toList, newWord < 2 ^ ((n + 1) * n / 2) ∧
        ∃ e, relabel (matrix (n + 1) (extend n word p)) e = matrix (n + 1) newWord := by
  intro p hp he
  have h := valid ⟨p, hp⟩ he
  change foundWitness n (extend n word p) next (row.find? (fun x => x.1 == p)) at h
  cases hfind : row.find? (fun x => x.1 == p) with
  | none => simp [hfind, foundWitness] at h
  | some entry =>
    rcases entry with ⟨_, target, code⟩
    rw [hfind] at h
    change isWitness (n + 1) (extend n word p) (Nat.succ_pos n) next target code at h
    obtain ⟨index, bound, valid⟩ := h
    obtain ⟨inj, adj_eq⟩ := valid
    let f := decodePerm (n + 1) (Nat.succ_pos n) code
    have inj' : Function.Injective f := fun _ _ => inj _ _
    let e := Equiv.ofBijective f ⟨inj', Finite.injective_iff_surjective.1 inj'⟩
    refine ⟨next[target], ?_, by simpa using bound, e, ?_⟩
    · exact Array.getElem_mem_toList index
    · funext i j
      exact adj_eq i j

theorem checked_layer_sound {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hrows : ∀ word ∈ previous.toList, ∃ row, checksRow n lower word next row) :
    Covers (n + 1) lower next.toList := by
  apply covers_succ hn hprevious
  intro word hword p hp he
  obtain ⟨row, hrow⟩ := hrows word hword
  exact checked_row_sound hrow p hp he

def checksLayer (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) : Prop :=
  ∀ i : Fin previous.size, checksRow n lower previous[i.val] next (rows[i.val]?.getD [])

instance (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) :
    Decidable (checksLayer n lower previous next rows) := by
  unfold checksLayer
  infer_instance

theorem checked_layer_indexed {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ} {rows : Array (List Witness)}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hchecked : checksLayer n lower previous next rows) :
    Covers (n + 1) lower next.toList := by
  apply checked_layer_sound hn hprevious
  intro word hword
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hword)
  exact ⟨rows[i]?.getD [], hchecked ⟨i, hi⟩⟩

private def profileDegree (n neighbors : ℕ) : ℕ :=
  ((List.range n).filter (fun i => neighbors.testBit i)).length

private theorem profileDegree_eq (n neighbors : ℕ) :
    profileDegree n neighbors = ∑ i : Fin n, if neighbors.testBit i.val then 1 else 0 := by
  induction n with
  | zero => simp [profileDegree]
  | succ n ih =>
    rw [profileDegree, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change profileDegree n neighbors + _ = _
    rw [ih]
    cases h : neighbors.testBit n <;> simp [h]

private def eligibleBool (n lower word neighbors : ℕ) : Bool :=
  let vertices := List.range n
  let deg := fun i => (vertices.filter (adj word i)).length
  let d := profileDegree n neighbors
  decide (2 * lower ≤ (vertices.map deg).sum + 2 * d) &&
    vertices.all (fun i => decide (d ≤ deg i + (if neighbors.testBit i then 1 else 0)))

private theorem length_filter_range_eq_sum (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ∑ i : Fin n, if f i.val then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc, ih]
    cases h : f n <;> simp [h]

private theorem sum_range_eq_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]
    simp

private theorem eligibleBool_of_eligible {n lower word neighbors : ℕ}
    (hw : word < 2 ^ (n * (n - 1) / 2))
    (h : Eligible n lower word neighbors) : eligibleBool n lower word neighbors = true := by
  obtain ⟨_, hD, hE⟩ := h
  let A := matrix (n + 1) (extend n word neighbors)
  have asym : Symmetric A := fun i j => adj_symm _ i.val j.val
  have loopless : Loopless A := fun i => by simp [A, matrix, adj]
  have previous : restrictLast A = matrix n word := by
    funext i j
    exact adj_extend_old i.isLt j.isLt
  have lastAdj (i : Fin n) : A (Fin.last n) i.castSucc = neighbors.testBit i.val :=
    adj_extend_last i.isLt hw
  have lastDeg : degree A (Fin.last n) = profileDegree n neighbors := by
    rw [degree, Fin.sum_univ_castSucc, profileDegree_eq, loopless]
    simp only [lastAdj, Bool.false_eq_true, if_false, add_zero]
  have oldDeg (i : Fin n) : degree A i.castSucc =
      degree (matrix n word) i + (if neighbors.testBit i.val then 1 else 0) := by
    have oldAdj (j : Fin n) : A i.castSucc j.castSucc = matrix n word i j :=
      congrFun (congrFun previous i) j
    rw [degree, Fin.sum_univ_castSucc, asym i.castSucc (Fin.last n)]
    simp only [oldAdj, lastAdj, degree]
  simp only [eligibleBool, Bool.and_eq_true, decide_eq_true_eq]
  have vertexDegree (i : Fin n) : ((List.range n).filter (adj word i.val)).length =
      degree (matrix n word) i := length_filter_range_eq_sum n _
  have sumDegrees : ((List.range n).map (fun i =>
      ((List.range n).filter (adj word i)).length)).sum = orderedEdges (matrix n word) := by
    rw [sum_range_eq_fin]
    simp only [orderedEdges, vertexDegree]
  constructor
  · rw [sumDegrees]
    change 2 * lower ≤ orderedEdges A at hE
    rwa [orderedEdges_restrictLast A asym loopless, previous, lastDeg] at hE
  · apply List.all_eq_true.2
    intro i hi
    let f : Fin n := ⟨i, List.mem_range.1 hi⟩
    have hdeg := hD f
    change degree A (Fin.last n) ≤ degree A f.castSucc at hdeg
    rw [lastDeg, oldDeg] at hdeg
    simpa [f, vertexDegree f] using decide_eq_true hdeg

private def validPermBool (n source target code : ℕ) : Bool :=
  let p := fun i => (code >>> (4 * i)) % 16 % n
  (List.range n).all fun j => (List.range j).all fun i =>
    !(p i == p j) && (adj source (p i) (p j) == adj target i j)

private theorem validPerm_of_bool {n : ℕ} {positive : 0 < n} {source target code : ℕ}
    (h : validPermBool n source target code = true) :
    validPerm n positive source target code := by
  simp only [validPermBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  let p := decodePerm n positive code
  have pair (i j : Fin n) (hle : i < j) :
      p i ≠ p j ∧ adj source (p i).val (p j).val = adj target i.val j.val := by
    have hh := h j.val j.isLt i.val hle
    exact ⟨fun hp => hh.1 (congrArg Fin.val hp), hh.2⟩
  constructor
  · intro i j heq
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((pair i j hlt).1 heq).elim
    · exact he
    · exact ((pair j i hgt).1 heq.symm).elim
  · intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (pair i j hlt).2
    · simp [adj]
    · rw [adj_symm source, adj_symm target]
      exact (pair j i hgt).2

private def foundBoolAt (n source : ℕ) (lookup : ℕ → Option ℕ) (w : Option Witness) : Bool :=
  match w with
  | none => false
  | some (_, target, code) =>
    match lookup target with
    | none => false
    | some word => decide (word < 2 ^ ((n + 1) * n / 2)) &&
      validPermBool (n + 1) source word code

private def foundBool (n source : ℕ) (next : Array ℕ) (w : Option Witness) : Bool :=
  foundBoolAt n source (fun i => next[i]?) w

private theorem foundWitness_of_bool {n source : ℕ} {next : Array ℕ} {w : Option Witness}
    (h : foundBool n source next w = true) : foundWitness n source next w := by
  cases w with
  | none => simp [foundBool, foundBoolAt] at h
  | some ent =>
    rcases ent with ⟨_, target, code⟩
    cases hget : next[target]? with
    | none => simp [foundBool, foundBoolAt, hget] at h
    | some word =>
      obtain ⟨ht, eq⟩ := Array.getElem?_eq_some_iff.1 hget
      simp only [foundBool, foundBoolAt, hget, Bool.and_eq_true, decide_eq_true_eq] at h
      unfold foundWitness isWitness
      refine ⟨ht, ?_, ?_⟩
      · simpa [eq] using h.1
      · simpa [eq] using validPerm_of_bool h.2

def independentProfiles (word : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let smaller := independentProfiles word n
    smaller ++ (smaller.filter (fun p =>
      (List.range n).all (fun i => !p.testBit i || !adj word i n))).map (fun p => p + 2 ^ n)

theorem mem_independentProfiles {word n p : ℕ} (hp : p < 2 ^ n)
    (h : ∀ i j : Fin n, p.testBit i.val = true → p.testBit j.val = true →
      adj word i.val j.val = false) :
    p ∈ independentProfiles word n := by
  induction n generalizing p with
  | zero =>
    have hz : p = 0 := by simpa using hp
    simp [hz, independentProfiles]
  | succ n ih =>
    let r := p % 2 ^ n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos _
    have hr : r < 2 ^ n := Nat.mod_lt _ hpos
    have rbit (i : Fin n) : r.testBit i.val = p.testBit i.val := by
      simp [r, Nat.testBit_mod_two_pow, i.isLt]
    have hsmall : r ∈ independentProfiles word n := by
      apply ih hr
      intro i j hi hj
      rw [rbit] at hi hj
      exact h i.castSucc j.castSucc hi hj
    let q := p / 2 ^ n
    have hq : q < 2 := by
      apply (Nat.div_lt_iff_lt_mul hpos).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hp
    have hp' : p = 2 ^ n * q + r := by
      simpa [q, r, Nat.add_comm] using (Nat.mod_add_div p (2 ^ n)).symm
    have hq' : q = 0 ∨ q = 1 := Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ hq)
    rw [independentProfiles, List.mem_append]
    rcases hq' with hzero | hone
    · left
      simpa [hp', hzero] using hsmall
    · right
      apply List.mem_map.2
      refine ⟨r, List.mem_filter.2 ⟨hsmall, ?_⟩, by simp [hp', hone, Nat.add_comm]⟩
      have lastBit : p.testBit n = true := by
        rw [hp', Nat.testBit_two_pow_mul_add q hr]
        simp [hone]
      rw [List.all_eq_true]
      intro i hi
      have hi' : i < n := List.mem_range.1 hi
      cases hiBit : r.testBit i
      · simp
      · have hiP : p.testBit i = true := (rbit ⟨i, hi'⟩).symm.trans hiBit
        have hnon := h (Fin.castSucc ⟨i, hi'⟩) (Fin.last n) hiP lastBit
        simpa using hnon

private def checksRowBool (n lower word : ℕ) (next : Array ℕ) (row : List Witness) : Bool :=
  decide (word < 2 ^ (n * (n - 1) / 2)) &&
    (independentProfiles word n).all (fun p =>
      !eligibleBool n lower word p ||
        foundBool n (extend n word p) next (row.find? (fun x => x.1 == p)))

def checksLayerBool (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) : Bool :=
  (List.finRange previous.size).all fun i =>
    checksRowBool n lower previous[i.val] next (rows[i.val]?.getD [])

private theorem checksRow_of_bool {n lower word : ℕ} {next : Array ℕ} {row : List Witness}
    (hr : checksRowBool n lower word next row = true) :
    checksRow n lower word next row := by
  intro p he
  simp only [checksRowBool, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hp := List.all_eq_true.1 hr.2 p.val (mem_independentProfiles p.isLt he.1)
  rw [eligibleBool_of_eligible hr.1 he, Bool.not_true, Bool.false_or] at hp
  exact foundWitness_of_bool hp

theorem checked_layer_of_bool {n lower : ℕ} {previous next : Array ℕ}
    {rows : Array (List Witness)}
    (h : checksLayerBool n lower previous next rows = true) :
    checksLayer n lower previous next rows := by
  intro i
  exact checksRow_of_bool (List.all_eq_true.1 h i (List.mem_finRange i))

def checksLayerWindow (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (List Witness)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    checksRowBool n lower (previous[i]?.getD 0) next (rows[i]?.getD [])

theorem checked_layer_of_window {n lower start length : ℕ}
    {previous next : Array ℕ} {rows : Array (List Witness)}
    (h : checksLayerWindow n lower previous next rows start length = true)
    (i : Fin previous.size) (hi : start ≤ i.val ∧ i.val < start + length) :
    checksRow n lower previous[i.val] next (rows[i.val]?.getD []) := by
  have hm : i.val ∈ List.range' start length := by
    rwa [List.mem_range'_1]
  have hr := List.all_eq_true.1 h i.val hm
  rw [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hr
  exact checksRow_of_bool hr

/-- Each entry uses 16 bits for the neighborhood, 16 for the target index, and
64 for the relabeling. Packing keeps the large tables cheap to elaborate. -/
def unpackWitnesses (packed : ℕ × ℕ) : List Witness :=
  (List.range packed.1).map fun i =>
    let entry := (packed.2 >>> (96 * i)) % 2 ^ 96
    (entry % 2 ^ 16, (entry >>> 16) % 2 ^ 16, entry >>> 32)

def checksPackedWindow (n lower : ℕ) (previous next : Array ℕ)
    (rows : Array (ℕ × ℕ)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    checksRowBool n lower (previous[i]?.getD 0) next (unpackWitnesses (rows[i]?.getD (0, 0)))

theorem checked_packed_window {n lower start length : ℕ}
    {previous next : Array ℕ} {rows : Array (ℕ × ℕ)}
    (h : checksPackedWindow n lower previous next rows start length = true)
    (i : Fin previous.size) (hi : start ≤ i.val ∧ i.val < start + length) :
    checksRow n lower previous[i.val] next (unpackWitnesses (rows[i.val]?.getD (0, 0))) := by
  have hr := List.all_eq_true.1 h i.val (List.mem_range'_1.2 hi)
  rw [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hr
  exact checksRow_of_bool hr

theorem checked_layer_packed {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ} {rows : Array (ℕ × ℕ)}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hchecked : ∀ i : Fin previous.size,
      checksRow n lower previous[i.val] next (unpackWitnesses (rows[i.val]?.getD (0, 0)))) :
    Covers (n + 1) lower next.toList := by
  apply checked_layer_sound hn hprevious
  intro word hword
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hword)
  exact ⟨_, hchecked ⟨i, hi⟩⟩

/-- Dense arrays of fixed-width graph words, with 64 words per chunk. -/
structure GraphWordTable where
  count : ℕ
  width : ℕ
  chunks : Array ℕ

def GraphWordTable.word (table : GraphWordTable) (i : ℕ) : ℕ :=
  ((table.chunks[i / 64]?.getD 0) >>> (table.width * (i % 64))) % 2 ^ table.width

def GraphWordTable.maskArray (table : GraphWordTable) : Array ℕ :=
  ((List.range table.count).map table.word).toArray

def GraphWordTable.lookup (table : GraphWordTable) (i : ℕ) : Option ℕ :=
  if i < table.count then some (table.word i) else none

@[simp] theorem GraphWordTable.size_maskArray (table : GraphWordTable) :
    table.maskArray.size = table.count := by simp [maskArray]

@[simp] theorem GraphWordTable.word_eq_getElem (table : GraphWordTable)
    (i : ℕ) (hi : i < table.maskArray.size) : table.maskArray[i] = table.word i := by
  simp [maskArray]

private theorem GraphWordTable.lookup_eq (table : GraphWordTable) (i : ℕ) :
    table.lookup i = table.maskArray[i]? := by
  by_cases hi : i < table.count
  · simp [lookup, maskArray, hi]
  · simp [lookup, maskArray, hi]

private def checksLookupWindow (n lower : ℕ) (previous : ℕ → Option ℕ) (next : GraphWordTable)
    (rows : Array (ℕ × ℕ)) (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    let word := (previous i).getD 0
    let witnesses := unpackWitnesses (rows[i]?.getD (0, 0))
    decide (word < 2 ^ (n * (n - 1) / 2)) &&
      (independentProfiles word n).all (fun p =>
        !eligibleBool n lower word p ||
          foundBoolAt n (extend n word p) next.lookup (witnesses.find? (fun x => x.1 == p)))

def checksWordTableWindow (n lower : ℕ) (previous : Array ℕ) (next : GraphWordTable)
    (rows : Array (ℕ × ℕ)) (start length : ℕ) : Bool :=
  checksLookupWindow n lower (fun i => previous[i]?) next rows start length

def checksTwoWordTablesWindow (n lower : ℕ) (previous next : GraphWordTable)
    (rows : Array (ℕ × ℕ)) (start length : ℕ) : Bool :=
  checksLookupWindow n lower previous.lookup next rows start length

theorem checked_word_table_window {n lower start length : ℕ}
    {previous : Array ℕ} {next : GraphWordTable} {rows : Array (ℕ × ℕ)}
    (h : checksWordTableWindow n lower previous next rows start length = true)
    (i : Fin previous.size) (hi : start ≤ i.val ∧ i.val < start + length) :
    checksRow n lower previous[i.val] next.maskArray (unpackWitnesses (rows[i.val]?.getD (0, 0))) := by
  have hm : checksPackedWindow n lower previous next.maskArray rows start length = true := by
    have hlookup : next.lookup = (fun j => next.maskArray[j]?) := funext next.lookup_eq
    simpa only [checksWordTableWindow, checksLookupWindow, checksPackedWindow, checksRowBool,
      hlookup, foundBool] using h
  exact checked_packed_window hm i hi

theorem checked_two_word_tables_window {n lower start length : ℕ}
    {previous next : GraphWordTable} {rows : Array (ℕ × ℕ)}
    (h : checksTwoWordTablesWindow n lower previous next rows start length = true)
    (i : Fin previous.maskArray.size) (hi : start ≤ i.val ∧ i.val < start + length) :
    checksRow n lower previous.maskArray[i.val] next.maskArray
      (unpackWitnesses (rows[i.val]?.getD (0, 0))) := by
  have hlookup : previous.lookup = (fun j => previous.maskArray[j]?) := funext previous.lookup_eq
  apply checked_word_table_window _ i hi
  simpa only [checksTwoWordTablesWindow, checksWordTableWindow, hlookup] using h

/-- Check the extensions of one graph against only the target words used by its witnesses. -/
def checkLocalExtensions (n lower word : ℕ) (targets : Array ℕ) (witnesses : ℕ × ℕ) : Bool :=
  checksRowBool n lower word targets (unpackWitnesses witnesses)

def checkTargetIndices (table : GraphWordTable) (targets : Array ℕ) (indices : List ℕ) : Bool :=
  (indices.all fun i => decide (i < table.count)) && (indices.map table.word == targets.toList)

theorem included_of_checked_target_indices {table : GraphWordTable} {targets : Array ℕ}
    {indices : List ℕ} (h : checkTargetIndices table targets indices = true) :
    targets.toList ⊆ table.maskArray.toList := by
  simp only [checkTargetIndices, Bool.and_eq_true, beq_iff_eq] at h
  intro word hword
  rw [← h.2] at hword
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hword
  have hi' : i < table.maskArray.size := by
    simpa only [GraphWordTable.size_maskArray] using of_decide_eq_true (List.all_eq_true.1 h.1 i hi)
  rw [← table.word_eq_getElem i hi']
  exact Array.getElem_mem_toList hi'

theorem covered_of_local_extensions {n lower : ℕ} (hn : 1 ≤ n)
    {previous next : Array ℕ}
    (hprevious : Covers n (lower - 2 * lower / (n + 1)) previous.toList)
    (hrows : ∀ word ∈ previous.toList, ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
      checkLocalExtensions n lower word targets witnesses = true ∧
        targets.toList ⊆ next.toList) :
    Covers (n + 1) lower next.toList := by
  apply covers_succ hn hprevious
  intro word hword p hp he
  obtain ⟨targets, witnesses, verified, included⟩ := hrows word hword
  obtain ⟨new, hnew, hbound, e, hiso⟩ := checked_row_sound (checksRow_of_bool verified) p hp he
  exact ⟨new, included hnew, hbound, e, hiso⟩

end Erdos23Enumeration
