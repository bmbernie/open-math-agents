import Erdos23N5Reduction
import Mathlib

/-!
The one-vertex pentagon case of Erdős 23.
The cut calculation is from @physbuzz's R3 (Left to Solve PR 7245).
The interval certificate is from @science-prince's revision of the
arithmetic proof introduced by @STARDUSTLC666 in PR 28599.
Both source files are Apache-2.0.
-/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23PentagonDeletion

def H1 : Prop := ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 24 → t ≤ a →
  ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)


namespace Pentagonal

abbrev Row := Fin 5 → ℕ
def good (a t : Row) : Prop := ∃ i,
  a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 25+t i*t (i+1)

def box (a l u : Row) : Bool := decide (∃ i : Fin 5,
  a i*a (i+1) + min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤ 25+l i*l (i+1))

def check (a l u : Row) : List (Fin 5) → Bool
  | [] => box a l u
  | i::s => box a l u || ((List.range (u i+1)).all fun x =>
      check a (Function.update l i x) (Function.update u i x) s)

lemma box_sound {a t l u : Row} (h : box a l u = true) (hl : l ≤ t) (hu : t ≤ u) :
    good a t := by
  obtain ⟨i, hi⟩ := of_decide_eq_true h
  refine ⟨i, ?_⟩
  exact (Nat.add_le_add_left (min_le_min
    (Nat.add_le_add (Nat.add_le_add (hu i) (hu (i+1))) (hu (i+3)))
    (Nat.add_le_add (hu (i+2)) (hu (i+4)))) _).trans
    (hi.trans (Nat.add_le_add_left (Nat.mul_le_mul (hl i) (hl (i+1))) _))

lemma sound (a t : Row) (s : List (Fin 5)) : ∀ l u,
    check a l u s = true → l ≤ t → t ≤ u → good a t := by
  induction s with
  | nil =>
    intro l u h hl hu
    exact box_sound (by simpa [check] using h) hl hu
  | cons i s ih =>
    intro l u h hl hu
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact box_sound h hl hu
    · apply ih (Function.update l i (t i)) (Function.update u i (t i))
        (List.all_eq_true.mp h (t i) (List.mem_range.mpr (Nat.lt_succ_of_le (hu i))) )
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hl j
      · intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          exact hu j

def through (p : ℕ → Bool) (n : ℕ) := (List.range (n+1)).all p
lemma at_le {p : ℕ → Bool} {n x : ℕ} (h : through p n = true) (hx : x ≤ n) :
    p x = true := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))

def slice (m : ℕ) :=
  let r := 24-5*m
  through (fun b => through (fun c => through (fun d =>
    let a : Row := ![m,m+b,m+c,m+d,m+(r-b-c-d)]
    check a (fun _ => 0) a [0,1,2,3,4]) (r-b-c)) (r-b)) r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma cert (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) : slice m = true := by
  interval_cases m <;> decide +kernel

lemma least (a t : Row) (ha : ∑ i, a i = 24) (ht : t ≤ a)
    (hm : ∀ i, a 0 ≤ a i) : good a t := by
  rw [Fin.sum_univ_five] at ha
  have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  by_cases h0 : a 0 = 0
  · refine ⟨0, ?_⟩
    calc
      a 0*a 1 + min (t 0+t 1+t 3) (t 2+t 4)
          = min (t 0+t 1+t 3) (t 2+t 4) := by simp [h0]
      _ ≤ t 2+t 4 := min_le_right _ _
      _ ≤ a 2+a 4 := Nat.add_le_add (ht 2) (ht 4)
      _ ≤ 24 := by omega
      _ ≤ 25 + t 0*t 1 := by omega
  · have hc := cert (a 0) (by omega) (by omega)
    have hb := at_le hc (show a 1-a 0 ≤ 24-5*a 0 by omega)
    have hd := at_le hb (show a 2-a 0 ≤ 24-5*a 0-(a 1-a 0) by omega)
    have he := at_le hd (show a 3-a 0 ≤ 24-5*a 0-(a 1-a 0)-(a 2-a 0) by omega)
    have row : (![a 0,a 0+(a 1-a 0),a 0+(a 2-a 0),a 0+(a 3-a 0),
        a 0+(24-5*a 0-(a 1-a 0)-(a 2-a 0)-(a 3-a 0))] : Row) = a := by
      funext i; fin_cases i <;> simp <;> omega
    change check _ (fun _ => 0) _ [0,1,2,3,4] = true at he
    rw [row] at he
    exact sound a t _ _ _ he (fun _ => Nat.zero_le _) ht

end Pentagonal

theorem arithmetic : H1 := by
  intro a t ha ht
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r+i)
  have hb : ∑ i, b i = 24 :=
    (Fintype.sum_equiv (Equiv.addLeft r) b a (fun _ => rfl)).trans ha
  obtain ⟨i, hi⟩ := Pentagonal.least b (fun i => t (r+i)) hb
    (fun j => ht (r+j)) (fun j => by simpa [b] using hr (r+j) (Finset.mem_univ _))
  exact ⟨r+i, by simpa [b, add_assoc] using hi⟩

lemma exceptional (cert : H1) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (x : Fin 25) (g : Fin 25 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 25 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (50:ℕ) := by
  classical
  let W := univ.erase x
  let tag (i : Fin 5) (u : Fin 25) : ℕ := if g u=i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 25) : ℕ := if G.Adj x u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 24 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : G.Adj x u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 25) := paint i (g u)
  let cost (u v : Fin 25) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr i u*nbr (i+1) v + nbr (i+1) u*nbr i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj x u ∧ G.Adj x v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr j u*nbr k v = 0 := by
        by_cases e : G.Adj x u
        · simp [nbr,e, show ¬G.Adj x v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 25 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib,box] at core
  change _ + (t i*t (i+1)+t (i+1)*t i) ≤ a i*a (i+1)+a (i+1)*a i at core
  rw [Nat.mul_comm (t (i+1)), Nat.mul_comm (a (i+1))] at core
  let count (b : Bool) := ∑ u ∈ W, if G.Adj x u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct : count true = t i + t (i+1) + t (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf : count false = t (i+2)+t (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  obtain ⟨b,hb⟩ : ∃ b, count b = min (t i + t (i+1)+t (i+3)) (t (i+2)+t (i+4)) := by
    rw [←ct,←cf]
    rcases le_total (count true) (count false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  let f (u : Fin 25) := if u=x then b else col u
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have parts := N5Reduction.decompose w sy (by intro i; simp [w]) univ (mem_univ x)
  have row : (∑ u ∈ W,w x u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(mem_erase.mp hu).1]
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(mem_erase.mp hu).1,(mem_erase.mp hv).1]
  change (∑ u,∑ v,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w x u) at parts
  rw [keep,row,hb] at parts
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 50; omega⟩


end Erdos23PentagonDeletion

