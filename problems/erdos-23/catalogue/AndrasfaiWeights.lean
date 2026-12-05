import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Finite weighted cuts on Andrásfai templates for the 23-vertex case.
The index (k) labels the template of degree (k+3).
-/

open Finset
open scoped BigOperators

namespace Erdos23Catalogue

private def compositions : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | n + 1, total =>
    (List.range (total + 1)).flatMap fun x =>
      (compositions n (total - x)).map (x :: ·)

private theorem ofFn_mem_compositions {n m : ℕ} (a : Fin n → ℕ)
    (ha : ∑ i, a i = m) : List.ofFn a ∈ compositions n m := by
  induction n generalizing m with
  | zero =>
    simp at ha
    simp [compositions, ← ha]
  | succ n ih =>
    rw [Fin.sum_univ_succ] at ha
    rw [List.ofFn_succ, compositions, List.mem_flatMap]
    refine ⟨a 0, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
    exact ⟨List.ofFn (fun i => a i.succ), ih _ (by omega), rfl⟩

/-- The number of classes in the Andrásfai template of degree `k + 3`. -/
def andOrder (k : ℕ) : ℕ := 3 * k + 8

instance (k : ℕ) : NeZero (andOrder k) := ⟨by simp [andOrder]⟩

private def cyc {k : ℕ} (j : ℕ) : Fin (andOrder k) := Fin.ofNat _ j

/-- Sum of a cyclic block of `k+3` consecutive class sizes. -/
def andWindow {k : ℕ} (w : Fin (andOrder k) → ℕ) (i : Fin (andOrder k)) : ℕ :=
  ∑ j : Fin (k + 3), w (i + cyc j.val)

private def reconstructed {k : ℕ} (base : ℕ) (e : Fin (andOrder k) → ℕ)
    (i : Fin (andOrder k)) : ℕ :=
  base + e i + e (i + cyc (k + 3)) + e (i + cyc (2 * (k + 3)))

/-- Monochromatic edges of a half-circle partition of a weighted Andrásfai template. -/
def andArcLoss {k : ℕ} (w : Fin (andOrder k) → ℕ) (r : Fin (andOrder k)) : ℕ :=
  ∑ i : Fin (andOrder k), ∑ j : Fin (andOrder k),
    if k + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k + 3) ∧
        (i.val < andOrder k / 2 ↔ j.val < andOrder k / 2)
    then w (i + r) * w (j + r) else 0

private def arcPairs : (k : ℕ) → Finset (Fin (andOrder k) × Fin (andOrder k))
  | 0 => {(0, 3), (4, 7)}
  | 1 => {(0, 4), (5, 9), (5, 10), (6, 10)}
  | 2 => {(0, 5), (0, 6), (1, 6), (7, 12), (7, 13), (8, 13)}
  | 3 => {(0, 6), (0, 7), (1, 7), (8, 14), (8, 15), (8, 16), (9, 15), (9, 16), (10, 16)}
  | 4 => {(0, 7), (0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (10, 17), (10, 18),
      (10, 19), (11, 18), (11, 19), (12, 19)}
  | 5 => {(0, 8), (0, 9), (0, 10), (1, 9), (1, 10), (2, 10), (11, 19), (11, 20),
      (11, 21), (11, 22), (12, 20), (12, 21), (12, 22), (13, 21), (13, 22), (14, 22)}
  | _ => ∅

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem arcPairs_eq (k : Fin 6) :
    arcPairs k.val = (univ ×ˢ univ).filter fun p =>
      k.val + 3 ≤ p.2.val - p.1.val ∧ p.2.val - p.1.val < 2 * (k.val + 3) ∧
        (p.1.val < andOrder k.val / 2 ↔ p.2.val < andOrder k.val / 2) := by
  fin_cases k <;> decide +kernel

private def andArcLossFast {k : ℕ} (w : Fin (andOrder k) → ℕ) (r : Fin (andOrder k)) : ℕ :=
  ∑ p ∈ arcPairs k, w (p.1 + r) * w (p.2 + r)

private theorem andArcLossFast_eq (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (r : Fin (andOrder k.val)) : andArcLossFast w r = andArcLoss w r := by
  rw [andArcLossFast, arcPairs_eq k, Finset.sum_filter, andArcLoss]
  exact Finset.sum_product' univ univ (fun i j =>
    if k.val + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k.val + 3) ∧
        (i.val < andOrder k.val / 2 ↔ j.val < andOrder k.val / 2)
    then w (i + r) * w (j + r) else 0)

theorem andArcLoss_eleven_formula (w : Fin (andOrder 1) → ℕ) (r : Fin (andOrder 1)) :
    andArcLoss w r = w (0 + r) * w (4 + r) + w (5 + r) * w (9 + r) +
      w (5 + r) * w (10 + r) + w (6 + r) * w (10 + r) := by
  rw [← andArcLossFast_eq (1 : Fin 6)]
  simp [andArcLossFast, arcPairs, add_assoc, add_comm]

private def reconstructedFromList (k base : ℕ) (e : List ℕ) (i : Fin (andOrder k)) : ℕ :=
  reconstructed base (fun j => e[j.val]?.getD 0) i

private def checkProfile (k base budget : ℕ) (e : List ℕ) : Bool :=
  (List.finRange (andOrder k)).any
    fun r => decide (andArcLossFast (reconstructedFromList k base e) r ≤ budget)

private def checkProfiles (k base excess budget : ℕ) : Bool :=
  (compositions (andOrder k) excess).all (checkProfile k base budget)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_fin23 (k : Fin 6) : checkProfiles k.val 1 (5 - k.val) 19 = true := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked_fin25 (k : Fin 2) : checkProfiles k.val 2 (3 - 2 * k.val) 19 = true := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem checked_fin22 (k : Fin 2) : checkProfiles k.val 2 (2 - 2 * k.val) 16 = true := by
  fin_cases k <;> decide +kernel

private theorem reconstructedFromList_ofFn {k : ℕ} (base : ℕ) (e : Fin (andOrder k) → ℕ) :
    reconstructedFromList k base (List.ofFn e) = reconstructed base e := by
  have he (i : Fin (andOrder k)) : (List.ofFn e)[i.val]?.getD 0 = e i := by
    simp
  funext i
  simp only [reconstructedFromList, reconstructed, he]

private theorem exists_arc_of_excess (k : Fin 6) (base excess budget : ℕ)
    (hcheck : checkProfiles k.val base excess budget = true) (e : Fin (andOrder k.val) → ℕ)
    (he : ∑ i, e i = excess) :
    ∃ r, andArcLoss (reconstructed base e) r ≤ budget := by
  have hc : (compositions (andOrder k.val) excess).all
      (checkProfile k.val base budget) = true := hcheck
  have hprof := List.all_eq_true.mp hc _ (ofFn_mem_compositions e he)
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hprof
  simp only [decide_eq_true_eq, reconstructedFromList_ofFn, andArcLossFast_eq k] at hr
  exact ⟨r, hr⟩

private theorem cyc_add {k : ℕ} (s t : ℕ) :
    (cyc (s + t) : Fin (andOrder k)) = cyc s + cyc t := by
  apply Fin.ext
  simp [cyc, Fin.val_add, Nat.add_mod]

private theorem cyc_val {k : ℕ} (i : Fin (andOrder k)) : cyc i.val = i := by
  apply Fin.ext
  simp [cyc]

private theorem sum_windows {k : ℕ} (w : Fin (andOrder k) → ℕ) :
    (∑ i, andWindow w i) = (k + 3) * ∑ i, w i := by
  unfold andWindow
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin (k + 3), ∑ i : Fin (andOrder k), w (i + cyc j.val))
        = ∑ _j : Fin (k + 3), ∑ i, w i := by
      exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight (cyc j.val)) w
    _ = (k + 3) * ∑ i, w i := by simp

private theorem three_windows {k : ℕ} (w : Fin (andOrder k) → ℕ)
    (i : Fin (andOrder k)) :
    andWindow w i + andWindow w (i + cyc (k + 3)) +
      andWindow w (i + cyc (2 * (k + 3))) = (∑ j, w j) + w i := by
  let h := k + 3
  have hsize : h + h + h = andOrder k + 1 := by simp [h, andOrder]; omega
  calc
    andWindow w i + andWindow w (i + cyc h) + andWindow w (i + cyc (2 * h))
        = ∑ j : Fin (h + h + h), w (i + cyc j.val) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [andWindow, Fin.val_castAdd, Fin.val_natAdd, cyc_add, add_assoc, two_mul, h]
    _ = ∑ j : Fin (andOrder k + 1), w (i + cyc j.val) := by
      exact Fintype.sum_equiv (finCongr hsize) _ _ (fun j => rfl)
    _ = (∑ j, w j) + w i := by
      rw [Fin.sum_univ_castSucc]
      have hz : (cyc (andOrder k) : Fin (andOrder k)) = 0 := by
        apply Fin.ext
        simp [cyc]
      simp only [Fin.val_castSucc, Fin.val_last, cyc_val, hz, add_zero]
      exact congrArg (· + w i) (Equiv.sum_comp (Equiv.addLeft i) w)

private theorem exists_andArcLoss_of_checked (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (vertices degree base excess budget : ℕ)
    (hbase : vertices + base = 3 * degree)
    (hexcess : andOrder k.val * degree + excess = (k.val + 3) * vertices)
    (hcheck : checkProfiles k.val base excess budget = true)
    (hw : ∑ i, w i = vertices) (hmin : ∀ i, degree ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ budget := by
  let e (i : Fin (andOrder k.val)) := andWindow w i - degree
  have hsum : (∑ i, e i) + andOrder k.val * degree = (k.val + 3) * vertices := by
    calc
      (∑ i, e i) + andOrder k.val * degree = ∑ i, (e i + degree) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = ∑ i, andWindow w i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hmin i)
      _ = (k.val + 3) * vertices := by rw [sum_windows, hw]
  have he : ∑ i, e i = excess := by omega
  have hrec : reconstructed base e = w := by
    funext i
    have h := three_windows w i
    have hmin₀ := hmin i
    have hmin₁ := hmin (i + cyc (k.val + 3))
    have hmin₂ := hmin (i + cyc (2 * (k.val + 3)))
    rw [hw] at h
    simp only [reconstructed, e]
    omega
  rw [← hrec]
  exact exists_arc_of_excess k base excess budget hcheck e he

/-- A 23-vertex weighted Andrásfai template of degree three through eight
and minimum weighted degree eight admits a half-circle cut of loss at most nineteen. -/
theorem exists_andArcLoss_le_of_min_window (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 23) (hmin : ∀ i, 8 ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ 19 := by
  refine exists_andArcLoss_of_checked k w 23 8 1 (5 - k.val) 19 (by decide)
    ?_ (checked_fin23 k) hw hmin
  have hk := k.isLt
  unfold andOrder
  omega

/-- The analogous bound at order 25 and minimum weighted degree nine.
The only Andrásfai degrees in this range above two are three and four. -/
theorem exists_andArcLoss_le_fin25 (k : Fin 2) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 25) (hmin : ∀ i, 9 ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ 19 := by
  refine exists_andArcLoss_of_checked (k.castLE (by decide : 2 ≤ 6)) w 25 9 2
    (3 - 2 * k.val) 19 (by decide) ?_ (checked_fin25 k) hw hmin
  have hk := k.isLt
  change (3 * k.val + 8) * 9 + (3 - 2 * k.val) = (k.val + 3) * 25
  omega

theorem exists_andArcLoss_le_fin22 (k : Fin 2) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 22) (hmin : ∀ i, 8 ≤ andWindow w i) :
    ∃ r, andArcLoss w r ≤ 16 := by
  refine exists_andArcLoss_of_checked (k.castLE (by decide : 2 ≤ 6)) w 22 8 2
    (2 - 2 * k.val) 16 (by decide) ?_ (checked_fin22 k) hw hmin
  have hk := k.isLt
  change (3 * k.val + 8) * 8 + (2 - 2 * k.val) = (k.val + 3) * 22
  omega

/-- Edges of the cyclic Andrásfai template, in terms of modular differences. -/
def andAdjacent {k : ℕ} (i j : Fin (andOrder k)) : Prop :=
  k + 3 ≤ (j - i).val ∧ (j - i).val < 2 * (k + 3)

private instance {k : ℕ} : DecidableRel (@andAdjacent k) := fun i j => by
  unfold andAdjacent
  infer_instance

private def arcMultiplicity (k : ℕ) (s : Fin (andOrder k)) : ℕ :=
  ((arcPairs k).filter fun p => p.2 - p.1 = s).card

private def arcMultiplicityBound : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | _ => 7

set_option maxRecDepth 10000 in
private theorem arcMultiplicity_add_neg_le (k : Fin 6) :
    ∀ s : Fin (andOrder k.val), arcMultiplicity k.val s + arcMultiplicity k.val (-s) ≤
      if andAdjacent 0 s then arcMultiplicityBound k.val else 0 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem andAdjacent_symm_fin (k : Fin 6) :
    ∀ i j : Fin (andOrder k.val), andAdjacent i j → andAdjacent j i := by
  fin_cases k <;> decide +kernel

private def andGraph (k : Fin 6) : SimpleGraph (Fin (andOrder k.val)) where
  Adj := andAdjacent
  symm := ⟨fun i j => andAdjacent_symm_fin k i j⟩
  loopless := ⟨fun i h => by
    have hl := h.1
    rw [sub_self, Fin.val_zero] at hl
    omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem andAdjacent_no_triangle (k : Fin 6) :
    ∀ i j l : Fin (andOrder k.val), andAdjacent i j → andAdjacent j l →
      ¬andAdjacent i l := by
  fin_cases k <;> decide +kernel

section ArcAverage

open SimpleGraph
open scoped Classical

private theorem weighted_template_edges_le (k : Fin 6) (e : Fin (andOrder k.val) → ℕ) :
    (∑ i, ∑ j, if andAdjacent i j then e i * e j else 0) ≤
      2 * ((∑ i, e i) ^ 2 / 4) := by
  let V := Σ i, Fin (e i)
  let B := (andGraph k).comap (Sigma.fst : V → Fin (andOrder k.val))
  have ht : B.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact andAdjacent_no_triangle k a.1 b.1 c.1 hab hbc hac
  have hsize : Fintype.card V = ∑ i, e i := by simp [V]
  have hMantel := CliqueFree.card_edgeFinset_le (r := 2) ht
  dsimp only at hMantel
  rw [hsize] at hMantel
  have hchoose : ((∑ i, e i) % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  simp only [hchoose, add_zero, Nat.reduceSub, mul_one, Nat.reduceMul] at hMantel
  have hcard : B.edgeFinset.card ≤ (∑ i, e i) ^ 2 / 4 :=
    hMantel.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have hsum : (∑ x : V, ∑ y : V, if B.Adj x y then (1 : ℕ) else 0) =
      ∑ i, ∑ j, if andAdjacent i j then e i * e j else 0 := by
    rw [Fintype.sum_sigma (fun x : V => ∑ y : V, if B.Adj x y then (1 : ℕ) else 0)]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs =>
      enter [2, a]
      rw [Fintype.sum_sigma (fun y : V => if B.Adj ⟨i, a⟩ y then (1 : ℕ) else 0)]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : andAdjacent i j <;> simp [B, andGraph, h]
  rw [← hsum]
  calc
    (∑ x : V, ∑ y : V, if B.Adj x y then (1 : ℕ) else 0) = 2 * B.edgeFinset.card := by
      rw [B.two_mul_card_edgeFinset, Finset.card_filter, ← Finset.sum_product']
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

set_option maxHeartbeats 1000000 in
private theorem sum_arc_extra_bound (k : Fin 6) (e : Fin (andOrder k.val) → ℕ) :
    (∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r)) ≤
      arcMultiplicityBound k.val * ((∑ i, e i) ^ 2 / 4) := by
  let Z (s : Fin (andOrder k.val)) := ∑ i, e i * e (i + s)
  have hreflect (s : Fin (andOrder k.val)) : Z (-s) = Z s := by
    symm
    calc
      Z s = ∑ i, e (i + s) * e (i + s + -s) := by
        unfold Z
        refine sum_congr rfl fun i _ => ?_
        rw [add_neg_cancel_right, mul_comm]
      _ = Z (-s) := Equiv.sum_comp (Equiv.addRight s) (fun i => e i * e (i + -s))
  have hgroup :
      (∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r)) =
        ∑ s, arcMultiplicity k.val s * Z s := by
    rw [sum_comm]
    calc
      (∑ p ∈ arcPairs k.val, ∑ r, e (p.1 + r) * e (p.2 + r)) =
          ∑ p ∈ arcPairs k.val, Z (p.2 - p.1) := by
        refine sum_congr rfl fun p _ => ?_
        calc
          (∑ r, e (p.1 + r) * e (p.2 + r)) =
              ∑ r, e (r + p.1) * e (r + p.1 + (p.2 - p.1)) := by
            refine sum_congr rfl fun r _ => ?_
            rw [add_comm p.1 r, add_assoc, add_comm p.1, sub_add_cancel, add_comm r p.2]
          _ = Z (p.2 - p.1) := Equiv.sum_comp (Equiv.addRight p.1)
            (fun i => e i * e (i + (p.2 - p.1)))
      _ = _ := by
        rw [← Finset.sum_fiberwise (arcPairs k.val)
          (fun p : Fin (andOrder k.val) × Fin (andOrder k.val) => p.2 - p.1)
          (fun p => Z (p.2 - p.1))]
        refine sum_congr rfl fun s _ => ?_
        calc
          _ = ∑ _p ∈ (arcPairs k.val).filter (fun p => p.2 - p.1 = s), Z s :=
            sum_congr rfl fun p hp => congrArg Z (Finset.mem_filter.mp hp).2
          _ = _ := by simp [arcMultiplicity]
  have hside : (∑ s, if andAdjacent 0 s then Z s else 0) =
      ∑ i, ∑ j, if andAdjacent i j then e i * e j else 0 := by
    trans ∑ s, ∑ i, if andAdjacent 0 s then e i * e (i + s) else 0
    · refine sum_congr rfl fun s _ => ?_
      by_cases hs : andAdjacent 0 s <;> simp [Z, hs]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc
      (∑ s, if andAdjacent 0 s then e i * e (i + s) else 0) =
          ∑ s, if andAdjacent i (s + i) then e i * e (s + i) else 0 := by
        simp [andAdjacent, add_comm i]
      _ = _ := Equiv.sum_comp (Equiv.addRight i)
        (fun j => if andAdjacent i j then e i * e j else 0)
  have hneg : (∑ s, arcMultiplicity k.val (-s) * Z s) =
      ∑ s, arcMultiplicity k.val s * Z s := by
    calc
      _ = ∑ s, arcMultiplicity k.val (-s) * Z (-s) := by
        refine sum_congr rfl fun s _ => ?_
        rw [hreflect]
      _ = _ := Equiv.sum_comp (Equiv.neg _) (fun s => arcMultiplicity k.val s * Z s)
  have hb :
      (∑ s, (arcMultiplicity k.val s + arcMultiplicity k.val (-s)) * Z s) ≤
        arcMultiplicityBound k.val * ∑ s, if andAdjacent 0 s then Z s else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have h := Nat.mul_le_mul_right (Z s) (arcMultiplicity_add_neg_le k s)
    by_cases hs : andAdjacent 0 s <;> simpa [hs] using h
  simp only [add_mul, sum_add_distrib, hneg, hside] at hb
  rw [hgroup]
  have hb' := hb.trans (Nat.mul_le_mul_left _ (weighted_template_edges_le k e))
  rw [← two_mul, ← Nat.mul_assoc, Nat.mul_comm (arcMultiplicityBound k.val) 2,
    Nat.mul_assoc] at hb'
  exact Nat.le_of_mul_le_mul_left hb' (by decide : 0 < 2)

private theorem arcAverage_numeric (k : Fin 6) :
    2 ≤ k.val →
      (arcPairs k.val).card * (andOrder k.val + 2 * (23 - andOrder k.val)) +
        arcMultiplicityBound k.val * ((23 - andOrder k.val) ^ 2 / 4) <
          20 * andOrder k.val := by
  fin_cases k <;> decide +kernel

private theorem arcAverage_numeric25 (k : Fin 6) :
    2 ≤ k.val →
      (arcPairs k.val).card * (andOrder k.val + 2 * (25 - andOrder k.val)) +
        arcMultiplicityBound k.val * ((25 - andOrder k.val) ^ 2 / 4) <
          26 * andOrder k.val := by
  fin_cases k <;> decide +kernel

private theorem exists_andArcLoss_le_of_average (k : Fin 6) (N budget : ℕ)
    (w : Fin (andOrder k.val) → ℕ) (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (havg : (arcPairs k.val).card * (andOrder k.val + 2 * (N - andOrder k.val)) +
      arcMultiplicityBound k.val * ((N - andOrder k.val) ^ 2 / 4) <
        (budget + 1) * andOrder k.val) :
    ∃ r, andArcLoss w r ≤ budget := by
  let e (i : Fin (andOrder k.val)) := w i - 1
  have hsplit (i) : w i = 1 + e i := by have := hpos i; dsimp [e]; omega
  have he : (∑ i, e i) = N - andOrder k.val := by
    unfold e
    rw [sum_tsub_distrib _ (fun i _ => hpos i)]
    simp [hw]
  have hrotate (i : Fin (andOrder k.val)) : (∑ r, e (i + r)) = ∑ r, e r := by
    calc
      (∑ r, e (i + r)) = ∑ r, e (r + i) := by simp only [add_comm i]
      _ = _ := Equiv.sum_comp (Equiv.addRight i) e
  have hsum :
      (∑ r, andArcLoss w r) = (arcPairs k.val).card * (andOrder k.val + 2 * (∑ i, e i)) +
        ∑ r, ∑ p ∈ arcPairs k.val, e (p.1 + r) * e (p.2 + r) := by
    simp_rw [← andArcLossFast_eq k, andArcLossFast, hsplit]
    rw [sum_comm (s := (univ : Finset (Fin (andOrder k.val)))) (t := arcPairs k.val)]
    have hs (p : Fin (andOrder k.val) × Fin (andOrder k.val)) :
        (∑ r, (1 + e (p.1 + r)) * (1 + e (p.2 + r))) =
          (andOrder k.val + 2 * (∑ i, e i)) + ∑ r, e (p.1 + r) * e (p.2 + r) := by
      simp only [add_mul, mul_add, one_mul, mul_one, sum_add_distrib, hrotate, sum_const,
        card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
      omega
    simp_rw [hs, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, sum_comm
      (s := arcPairs k.val) (t := (univ : Finset (Fin (andOrder k.val))))]
    rw [Nat.mul_add]
  by_contra! hn
  have hlo : (budget + 1) * andOrder k.val ≤ ∑ r, andArcLoss w r := by
    simpa [mul_comm] using (sum_le_sum (s := (univ : Finset (Fin (andOrder k.val))))
      (f := fun _ => budget + 1) (g := andArcLoss w) (fun r _ => hn r))
  have hhi := sum_arc_extra_bound k e
  rw [he] at hhi hsum
  omega

/-- A blow-up with at least fourteen nonempty classes and twenty-three vertices
has a half-circle cut of cost at most nineteen, by the average over rotations. -/
theorem exists_andArcLoss_le_fin23_of_fourteen (k : Fin 6) (hk : 2 ≤ k.val)
    (w : Fin (andOrder k.val) → ℕ) (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 19 :=
  exists_andArcLoss_le_of_average k 23 19 w hw hpos (arcAverage_numeric k hk)

theorem exists_andArcLoss_le_fin25_of_fourteen (k : Fin 6) (hk : 2 ≤ k.val)
    (w : Fin (andOrder k.val) → ℕ) (hw : ∑ i, w i = 25) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 25 :=
  exists_andArcLoss_le_of_average k 25 25 w hw hpos (arcAverage_numeric25 k hk)

end ArcAverage

private theorem dot_le_pair_totals (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    a * c + b * d ≤ (a + b - 1) * (c + d - 1) + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega,
    show c + 1 + (d + 1) - 1 = c + d + 1 by omega]
  nlinarith

private theorem two_mul_dot_le_of_opposite {a b c d : ℕ} (ha : a ≤ b) (hc : d ≤ c) :
    2 * (a * c + b * d) ≤ (a + b) * (c + d) := by
  have ha' : (a : ℤ) ≤ b := by exact_mod_cast ha
  have hc' : (d : ℤ) ≤ c := by exact_mod_cast hc
  have hp := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hc')
  exact_mod_cast (show 2 * ((a : ℤ) * c + b * d) ≤ (a + b) * (c + d) by nlinarith)

private theorem dot_align {a b c d budget : ℕ} (h : budget + 1 ≤ a * c + b * d)
    (hprod : (a + b) * (c + d) < 2 * (budget + 1)) :
    (a < b ↔ c < d) ∧ a ≠ b ∧ c ≠ d := by
  have hnor (ha : a ≤ b) (hc : d ≤ c) : False := by
    have := two_mul_dot_le_of_opposite ha hc
    omega
  have hrev (ha : b ≤ a) (hc : c ≤ d) : False := by
    have h' := two_mul_dot_le_of_opposite ha hc
    rw [add_comm b a, add_comm d c, add_comm (b * d) (a * c)] at h'
    omega
  refine ⟨⟨fun h' => lt_of_not_ge (fun hc => hnor h'.le hc),
    fun h' => lt_of_not_ge (fun ha => hrev ha h'.le)⟩, ?_, ?_⟩
  · intro hab
    obtain hc | hc := le_total c d
    · exact hrev hab.ge hc
    · exact hnor hab.le hc
  · intro hcd
    obtain ha | ha := le_total a b
    · exact hnor ha hcd.ge
    · exact hrev ha hcd.le

private theorem four_cycle_weight_ge {a b c d : ℕ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
    (h : a + b + c + d = 19) (hab : 19 ≤ a * b)
    (hbc : 19 ≤ b * c) (hda : 19 ≤ d * a) : 4 ≤ a := by
  by_contra! hlt
  obtain h1 | h2 | h3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  · subst a
    simp only [one_mul, mul_one] at hab hda
    omega
  · subst a
    rw [mul_comm d] at hda
    omega
  · subst a
    rw [mul_comm d] at hda
    have hb : 7 ≤ b := by omega
    have hd : 7 ≤ d := by omega
    have hp := Nat.mul_le_mul (show b ≤ 8 by omega) (show c ≤ 2 by omega)
    omega

private theorem four_cycle_pair_prod_le {a b c d : ℕ} (h : a + b + c + d = 19)
    (hc : 4 ≤ c) (hd : 4 ≤ d) (hcd : 19 ≤ c * d) :
    (a + 1) * (b + 1) ≤ 36 := by
  have hsum : (a + 1) + (b + 1) ≤ 12 := by
    by_contra! hh
    have hc' : c = 4 := by omega
    have hd' : d = 4 := by omega
    simp [hc', hd'] at hcd
  have hm := four_mul_le_sq_add (a + 1) (b + 1)
  have hh := Nat.pow_le_pow_left hsum 2
  rw [mul_assoc] at hm
  omega

private theorem four_cycle_weight_ge25 {a b c d : ℕ}
    (hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)
    (h : a + b + c + d = 21) (hab : 25 ≤ a * b)
    (hbc : 25 ≤ b * c) (hda : 25 ≤ d * a) : 5 ≤ a := by
  by_contra! hlt
  obtain h1 | h2 | h3 | h4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  · subst a
    simp only [one_mul, mul_one] at hab hda
    omega
  · subst a
    rw [mul_comm d] at hda
    omega
  · subst a
    rw [mul_comm d] at hda
    omega
  · subst a
    rw [mul_comm d] at hda
    have hb : 7 ≤ b := by omega
    have hd : 7 ≤ d := by omega
    by_cases hc : c = 3
    · have hp := Nat.mul_le_mul (show b ≤ 7 by omega) (show c ≤ 3 by omega)
      omega
    · have hp := Nat.mul_le_mul (show b ≤ 9 by omega) (show c ≤ 2 by omega)
      omega

private theorem sum_fin_eight (w : Fin 8 → ℕ) :
    (∑ i, w i) = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + w 7)))))) := by
  iterate 7 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_one]
  rfl

set_option maxHeartbeats 1000000 in
/-- The four half-circle cuts for eight classes have a cheap cut because
three align the opposite pairs in reverse order and one in the same order. -/
private theorem exists_andArcLoss_eight (N budget : ℕ) (w : Fin (andOrder 0) → ℕ)
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (hfour : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      a + b + c + d = N - 4 →
      budget ≤ a * b → budget ≤ b * c → budget ≤ c * d → budget ≤ d * a →
      (a + 1) * (b + 1) < 2 * (budget + 1)) :
    ∃ r, andArcLoss w r ≤ budget := by
  by_contra! hn
  let x (i : Fin 4) := w (Fin.ofNat _ i.val)
  let y (i : Fin 4) := w (Fin.ofNat _ (i.val + 4))
  let u (i : Fin 4) := x i + y i - 1
  have hlu (i : Fin 4) : 0 < u i := by
    have ha : 0 < x i := hpos _
    have hb : 0 < y i := hpos _
    change 0 < x i + y i - 1
    omega
  have hu (i : Fin 4) : x i + y i = u i + 1 := by
    have := hlu i
    dsimp [u] at *
    omega
  have htotal : u 0 + u 1 + u 2 + u 3 = N - 4 := by
    have hs : x 0 + y 0 + (x 1 + y 1) + (x 2 + y 2) + (x 3 + y 3) = N := by
      have h := (sum_fin_eight w).symm.trans hw
      change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + w 7)))))) = N at h
      change w 0 + w 4 + (w 1 + w 5) + (w 2 + w 6) + (w 3 + w 7) = N
      omega
    rw [hu 0, hu 1, hu 2, hu 3] at hs
    omega
  have hxp (i : Fin 4) : 0 < x i := hpos _
  have hyp (i : Fin 4) : 0 < y i := hpos _
  have hdot03 : budget + 1 ≤ x 0 * x 3 + y 0 * y 3 := by
    have h := hn 0
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 0 * w 3 + w 4 * w 7 at h
    exact h
  have hdot01 : budget + 1 ≤ x 0 * y 1 + y 0 * x 1 := by
    have h := hn 1
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 1 * w 4 + w 5 * w 0 at h
    change budget + 1 ≤ w 0 * w 5 + w 4 * w 1
    rw [mul_comm (w 0), mul_comm (w 4)]
    omega
  have hdot12 : budget + 1 ≤ x 1 * y 2 + y 1 * x 2 := by
    have h := hn 2
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 2 * w 5 + w 6 * w 1 at h
    change budget + 1 ≤ w 1 * w 6 + w 5 * w 2
    rw [mul_comm (w 1), mul_comm (w 5)]
    omega
  have hdot23 : budget + 1 ≤ x 2 * y 3 + y 2 * x 3 := by
    have h := hn 3
    rw [← andArcLossFast_eq (0 : Fin 6)] at h
    simp [andArcLossFast, arcPairs] at h
    change budget < w 3 * w 6 + w 7 * w 2 at h
    change budget + 1 ≤ w 2 * w 7 + w 6 * w 3
    rw [mul_comm (w 2), mul_comm (w 6)]
    omega
  have hup (i j : Fin 4) (h : budget + 1 ≤ x i * y j + y i * x j) :
      budget ≤ u i * u j := by
    have hp := dot_le_pair_totals (x i) (y i) (y j) (x j) (hxp i) (hyp i) (hyp j) (hxp j)
    rw [add_comm (y j)] at hp
    change _ ≤ u i * u j + 1 at hp
    omega
  have hp03 : budget ≤ u 0 * u 3 := by
    have hp := dot_le_pair_totals (x 0) (y 0) (x 3) (y 3) (hxp _) (hyp _) (hxp _) (hyp _)
    change _ ≤ u 0 * u 3 + 1 at hp
    omega
  have hp01 := hup 0 1 hdot01
  have hp12 := hup 1 2 hdot12
  have hp23 := hup 2 3 hdot23
  have hp30 : budget ≤ u 3 * u 0 := by rwa [mul_comm]
  have hp32 : budget ≤ u 3 * u 2 := by rwa [mul_comm]
  have hp21 : budget ≤ u 2 * u 1 := by rwa [mul_comm]
  have hp10 : budget ≤ u 1 * u 0 := by rwa [mul_comm]
  have hsign03 := dot_align hdot03 (by
    rw [hu, hu]
    exact hfour _ _ _ _ (hlu 0) (hlu 3) (hlu 2) (hlu 1) (by omega) hp03 hp32 hp21 hp10)
  have hsign01 := dot_align hdot01 (by
    rw [add_comm (y 1), hu, hu]
    exact hfour _ _ _ _ (hlu 0) (hlu 1) (hlu 2) (hlu 3) htotal hp01 hp12 hp23 hp30)
  have hsign12 := dot_align hdot12 (by
    rw [add_comm (y 2), hu, hu]
    exact hfour _ _ _ _ (hlu 1) (hlu 2) (hlu 3) (hlu 0) (by omega) hp12 hp23 hp30 hp01)
  have hsign23 := dot_align hdot23 (by
    rw [add_comm (y 3), hu, hu]
    exact hfour _ _ _ _ (hlu 2) (hlu 3) (hlu 0) (hlu 1) (by omega) hp23 hp30 hp01 hp12)
  omega

theorem exists_andArcLoss_le_fin23_eight (w : Fin (andOrder 0) → ℕ)
    (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 19 := by
  apply exists_andArcLoss_eight 23 19 w hw hpos
  intro a b c d ha hb hc hd h hab hbc hcd hda
  have hc' := four_cycle_weight_ge ⟨hc, hd, ha, hb⟩ (by omega) hcd hda hbc
  have hd' := four_cycle_weight_ge ⟨hd, ha, hb, hc⟩ (by omega) hda hab hcd
  exact (four_cycle_pair_prod_le h hc' hd' hcd).trans_lt (by decide)

theorem exists_andArcLoss_le_fin25_eight (w : Fin (andOrder 0) → ℕ)
    (hw : ∑ i, w i = 25) (hpos : ∀ i, 0 < w i) :
    ∃ r, andArcLoss w r ≤ 25 := by
  apply exists_andArcLoss_eight 25 25 w hw hpos
  intro a b c d ha hb hc hd h hab hbc hcd hda
  have hc' := four_cycle_weight_ge25 ⟨hc, hd, ha, hb⟩ (by omega) hcd hda hbc
  have hd' := four_cycle_weight_ge25 ⟨hd, ha, hb, hc⟩ (by omega) hda hab hcd
  have hsum : (a + 1) + (b + 1) ≤ 13 := by omega
  have hh := Nat.pow_le_pow_left hsum 2
  have hm := four_mul_le_sq_add (a + 1) (b + 1)
  rw [mul_assoc] at hm
  omega

section

open scoped Classical

private noncomputable def fiberCount {V W : Type*} [Fintype V] (f : V → W) (i : W) : ℕ :=
  (univ.filter fun x => f x = i).card

private theorem sum_comp_fiberCount {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (h : W → ℕ) :
    (∑ x, h (f x)) = ∑ i, fiberCount f i * h i := by
  rw [← Finset.sum_fiberwise (univ : Finset V) f (fun x => h (f x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (∑ x ∈ (univ : Finset V).filter (fun x => f x = i), h (f x))
        = ∑ _x ∈ (univ : Finset V).filter (fun x => f x = i), h i :=
      Finset.sum_congr rfl fun x hx => congrArg h (Finset.mem_filter.mp hx).2
    _ = fiberCount f i * h i := by simp [fiberCount]

private theorem sum_matrix_fiberCount {V W : Type*} [Fintype V] [Fintype W]
    (f : V → W) (h : W → W → ℕ) :
    (∑ x, ∑ y, h (f x) (f y)) =
      ∑ i, ∑ j, fiberCount f i * fiberCount f j * h i j := by
  calc
    (∑ x, ∑ y, h (f x) (f y)) =
        ∑ x, ∑ j, fiberCount f j * h (f x) j :=
      Finset.sum_congr rfl fun x _ => sum_comp_fiberCount f (h (f x))
    _ = ∑ i, fiberCount f i * (∑ j, fiberCount f j * h i j) :=
      sum_comp_fiberCount f (fun i => ∑ j, fiberCount f j * h i j)
    _ = _ := by simp_rw [Finset.mul_sum, Nat.mul_assoc]

private theorem min_window_of_neighbor_degrees {V : Type*} [Fintype V] (k : ℕ)
    (G : SimpleGraph V) (d : ℕ)
    (f : V → Fin (andOrder k)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (hd : ∀ x, d ≤ G.degree x) (i : Fin (andOrder k)) :
    d ≤ andWindow (fiberCount f) i := by
  obtain ⟨x, hx⟩ := hf (i - cyc (k + 3))
  have hy (y : V) (hxy : G.Adj x y) :
      ∃ j : Fin (k + 3), f y = i + cyc j.val := by
    have ⟨hlo, hhi⟩ := he x y hxy
    let j : Fin (k + 3) := ⟨(f y - f x).val - (k + 3), by omega⟩
    refine ⟨j, ?_⟩
    have hdiff : f y - f x = cyc (k + 3) + cyc j.val := by
      rw [← cyc_add, show k + 3 + j.val = (f y - f x).val by dsimp [j]; omega, cyc_val]
    have heq := congrArg (· + f x) hdiff
    rw [sub_add_cancel, hx] at heq
    calc
      f y = cyc (k + 3) + cyc j.val + (i - cyc (k + 3)) := heq
      _ = i + cyc j.val := by abel
  calc
    d ≤ G.degree x := hd x
    _ = ∑ y : V, if G.Adj x y then 1 else 0 := by
      rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree]
      congr 1
      ext y
      simp [SimpleGraph.mem_neighborFinset]
    _ ≤ ∑ y : V, ∑ j : Fin (k + 3), if f y = i + cyc j.val then 1 else 0 := by
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : G.Adj x y
      · obtain ⟨j, hj⟩ := hy y hxy
        have hsingle : (if f y = i + cyc j.val then (1 : ℕ) else 0) ≤
            ∑ j : Fin (k + 3), if f y = i + cyc j.val then (1 : ℕ) else 0 :=
          (Finset.single_le_sum (s := (univ : Finset (Fin (k + 3))))
            (f := fun j => if f y = i + cyc j.val then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        rw [if_pos hj] at hsingle
        simpa only [if_pos hxy] using hsingle
      · simp [hxy]
    _ = andWindow (fiberCount f) i := by
      rw [Finset.sum_comm]
      unfold andWindow
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_boole]
      simp only [Nat.cast_id, fiberCount]
      congr 1
      ext z
      simp

/-- A cyclic Andrásfai template of degree `k+3` can receive a surjective
homomorphism from a graph of minimum degree `d` only if the average weighted
template degree is at least `d`. -/
theorem andrasfai_degree_bound {V : Type*} [Fintype V] (k : ℕ)
    (G : SimpleGraph V) (d : ℕ)
    (f : V → Fin (andOrder k)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (hd : ∀ x, d ≤ G.degree x) :
    andOrder k * d ≤ (k + 3) * Fintype.card V := by
  have hsum : ∑ i, fiberCount f i = Fintype.card V := by
    simpa using (sum_comp_fiberCount f (fun _ => 1)).symm
  calc
    andOrder k * d = ∑ _i : Fin (andOrder k), d := by simp
    _ ≤ ∑ i, andWindow (fiberCount f) i :=
      Finset.sum_le_sum fun i _ => min_window_of_neighbor_degrees k G d f hf he hd i
    _ = (k + 3) * Fintype.card V := by rw [sum_windows, hsum]

private theorem val_sub_of_le {k : ℕ} {i j : Fin (andOrder k)} (h : i ≤ j) :
    (j - i).val = j.val - i.val := by
  have hij : i.val ≤ j.val := h
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub, show andOrder k - i.val + j.val = (j.val - i.val) + andOrder k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem exists_cut_of_andrasfai_map_using {V : Type*} [Fintype V]
    (k : Fin 6) (G : SimpleGraph V) (d b : ℕ)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, d ≤ G.degree x)
    (harc : ∀ w : Fin (andOrder k.val) → ℕ, (∑ i, w i) = Fintype.card V →
      (∀ i, 0 < w i) → (∀ i, d ≤ andWindow w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  let w := fiberCount f
  have hw : ∑ i, w i = Fintype.card V := by
    have h := sum_comp_fiberCount f (fun _ => 1)
    simpa [w] using h.symm
  have hpos (i : Fin (andOrder k.val)) : 0 < w i := by
    obtain ⟨x, hx⟩ := hf i
    unfold w fiberCount
    refine Finset.card_pos.mpr ⟨x, ?_⟩
    simp [hx]
  obtain ⟨r, hr⟩ := harc w hw hpos (min_window_of_neighbor_degrees k G d f hf he hd)
  let g (x : V) := f x - r
  let c (x : V) : Bool := decide ((g x).val < andOrder k.val / 2)
  let forward (x y : V) : ℕ := if G.Adj x y ∧ g x < g y ∧ c x = c y then 1 else 0
  let kernel (i j : Fin (andOrder k.val)) : ℕ :=
    if k.val + 3 ≤ j.val - i.val ∧ j.val - i.val < 2 * (k.val + 3) ∧
      (i.val < andOrder k.val / 2 ↔ j.val < andOrder k.val / 2) then 1 else 0
  have he' (x y : V) (hxy : G.Adj x y) : andAdjacent (g x) (g y) := by
    simpa [andAdjacent, g, sub_sub_sub_cancel_right] using he x y hxy
  have hs (x y : V) :
      (if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = forward x y + forward y x := by
    by_cases hxy : G.Adj x y
    · have hne : g x ≠ g y := by
        intro heq
        have h := (he' x y hxy).1
        rw [heq, sub_self, Fin.val_zero] at h
        omega
      obtain hlt | hgt := lt_or_gt_of_ne hne
      · simp [forward, hxy, hxy.symm, hlt, not_lt_of_gt hlt]
      · simp [forward, hxy, hxy.symm, hgt, not_lt_of_gt hgt, eq_comm (a := c y)]
    · have hyx : ¬ G.Adj y x := fun hyx => hxy hyx.symm
      simp [forward, hxy, hyx]
  have hm (x y : V) : forward x y ≤ kernel (g x) (g y) := by
    by_cases h : G.Adj x y ∧ g x < g y ∧ c x = c y
    · have he'' := he' x y h.1
      unfold andAdjacent at he''
      rw [val_sub_of_le h.2.1.le] at he''
      have hc : (g x).val < andOrder k.val / 2 ↔ (g y).val < andOrder k.val / 2 := by
        simpa [c] using h.2.2
      simp [forward, kernel, h, he''.1, he''.2, hc]
    · simp [forward, h]
  have fibers (i : Fin (andOrder k.val)) : fiberCount g i = w (i + r) := by
    unfold fiberCount w
    congr 1
    ext x
    simp [g, sub_eq_iff_eq_add]
  have hforward : (∑ x, ∑ y, forward x y) ≤ andArcLoss w r := by
    calc
      (∑ x, ∑ y, forward x y) ≤ ∑ x, ∑ y, kernel (g x) (g y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hm x y
      _ = ∑ i, ∑ j, fiberCount g i * fiberCount g j * kernel i j :=
        sum_matrix_fiberCount g kernel
      _ = andArcLoss w r := by
        simp only [andArcLoss, kernel, fibers]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split <;> simp
  refine ⟨c, ?_⟩
  simp_rw [hs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => forward y x)]
  omega

/-- Pull back a nineteen-edge cut from a surjective map to a cyclic
Andrásfai template. Edges missing from the template blow-up can only improve the cut. -/
theorem exists_cut_of_andrasfai_map (k : Fin 6) (G : SimpleGraph (Fin 23))
    (f : Fin 23 → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, 8 ≤ G.degree x) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 :=
  exists_cut_of_andrasfai_map_using k G 8 19 f hf he hd fun w hw _ =>
    exists_andArcLoss_le_of_min_window k w (by simpa using hw)

theorem exists_cut_of_andrasfai_map_fin25 (k : Fin 2) (G : SimpleGraph (Fin 25))
    (f : Fin 25 → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, 9 ≤ G.degree x) :
    ∃ c : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 :=
  exists_cut_of_andrasfai_map_using (k.castLE (by decide : 2 ≤ 6)) G 9 19 f hf he hd fun w hw _ =>
    exists_andArcLoss_le_fin25 k w (by simpa using hw)

theorem exists_cut_of_andrasfai_map_card22 {V : Type*} [Fintype V] (k : Fin 2)
    (G : SimpleGraph V) (hcard : Fintype.card V = 22)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y)) (hd : ∀ x, 8 ≤ G.degree x) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 :=
  exists_cut_of_andrasfai_map_using (k.castLE (by decide : 2 ≤ 6)) G 8 16 f hf he hd fun w hw _ =>
    exists_andArcLoss_le_fin22 k w (hcard ▸ hw)

/-- A weighted arc bound valid for all nonempty fibers gives a cut in any graph
with a surjective adjacency-preserving map to the template. -/
theorem exists_cut_of_andrasfai_map_of_weighted_cut {V : Type*} [Fintype V]
    (k : Fin 6) (G : SimpleGraph V) (b : ℕ)
    (f : V → Fin (andOrder k.val)) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → andAdjacent (f x) (f y))
    (harc : ∀ w : Fin (andOrder k.val) → ℕ, (∑ i, w i) = Fintype.card V →
      (∀ i, 0 < w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b :=
  exists_cut_of_andrasfai_map_using k G 0 b f hf he (fun _ => Nat.zero_le _) fun w hw hp _ =>
    harc w hw hp

end

private def pentagonColor (r i : Fin 5) : Bool :=
  decide (i - r = 2 ∨ i - r = 4)

private theorem pentagonColor_eq_of_adj :
    ∀ r i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      (pentagonColor r i = pentagonColor r j ↔
        (i = r ∧ j = r + 1) ∨ (j = r ∧ i = r + 1)) := by
  decide +kernel

private theorem pentagonColor_coverage :
    ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      (∑ r : Fin 5, if pentagonColor r i = pentagonColor r j then (1 : ℕ) else 0) = 1 := by
  decide +kernel

section

open scoped Classical

private theorem ordered_sum_eq_twice_edge_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, ← Finset.sum_product']
  rfl

/-- A graph mapped into the pentagon has a cut losing at most one fifth
of its edges, rounded down. -/
theorem exists_cut_of_pentagon_map_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (b : ℕ) (he : G.edgeFinset.card ≤ 5 * b + 4) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  let loss (r : Fin 5) := ∑ x : V, ∑ y : V,
    if G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y) then (1 : ℕ) else 0
  have hsum : (∑ r, loss r) = 2 * G.edgeFinset.card := by
    dsimp only [loss]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [← ordered_sum_eq_twice_edge_card G]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · simpa [hxy] using pentagonColor_coverage (f x) (f y) (hf x y hxy)
    · simp [hxy]
  have hex : ∃ r, loss r ≤ 2 * b := by
    by_contra! h
    have heven (r : Fin 5) : ∃ m, loss r = 2 * m := by
      let M : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
          symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, hxy.2.symm⟩⟩
          loopless := ⟨fun x hx => G.loopless.irrefl x hx.1⟩ }
      refine ⟨_, Eq.trans ?_ (ordered_sum_eq_twice_edge_card M)⟩
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
      · simp [M, hxy]
      · simp [M, hxy]
    have hlow : 5 * (2 * b + 2) ≤ ∑ r, loss r := by
      calc
        5 * (2 * b + 2) = ∑ _r : Fin 5, (2 * b + 2) := by simp
        _ ≤ ∑ r, loss r := by
          refine Finset.sum_le_sum fun r _ => ?_
          obtain ⟨m, hm⟩ := heven r
          have hr := h r
          omega
    omega
  obtain ⟨r, hr⟩ := hex
  exact ⟨fun x => pentagonColor r (f x), hr⟩

private theorem exists_cut_of_pentagon_map_width {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (width : ℕ) (hv : 2 * Fintype.card V < 5 * (width + 1)) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
      2 * (width ^ 2 / 4) := by
  let w := fiberCount f
  have hw : ∑ i, w i = Fintype.card V := by
    simpa [w] using (sum_comp_fiberCount f (fun _ => 1)).symm
  have hex : ∃ r, w r + w (r + 1) ≤ width := by
    by_contra! h
    have hs : 5 * (width + 1) ≤ ∑ r : Fin 5, (w r + w (r + 1)) := by
      calc
        5 * (width + 1) = ∑ _r : Fin 5, (width + 1) := by simp
        _ ≤ ∑ r, (w r + w (r + 1)) := Finset.sum_le_sum fun r _ => h r
    rw [Finset.sum_add_distrib] at hs
    have hshift : (∑ r, w (r + 1)) = ∑ r, w r := Equiv.sum_comp (Equiv.addRight 1) w
    rw [hshift, hw] at hs
    omega
  obtain ⟨r, hr⟩ := hex
  have hprod : w r * w (r + 1) ≤ width ^ 2 / 4 := by
    have hle : 0 ≤ (w r : ℤ) := by positivity
    have hle' : 0 ≤ (w (r + 1) : ℤ) := by positivity
    have hsum : (w r : ℤ) + (w (r + 1) : ℤ) ≤ width := by exact_mod_cast hr
    have haux : 4 * ((w r : ℤ) * (w (r + 1) : ℤ)) ≤ (width : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((w r : ℤ) - (w (r + 1) : ℤ)),
        mul_nonneg (sub_nonneg.mpr hsum)
          (show 0 ≤ (width : ℤ) + (w r : ℤ) + (w (r + 1) : ℤ) by positivity)]
    have hnat : 4 * (w r * w (r + 1)) ≤ width ^ 2 := by exact_mod_cast haux
    omega
  let h (i j : Fin 5) : ℕ :=
    (if i = r ∧ j = r + 1 then 1 else 0) + (if i = r + 1 ∧ j = r then 1 else 0)
  refine ⟨fun x => pentagonColor r (f x), ?_⟩
  calc
    (∑ x, ∑ y, if G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
          then (1 : ℕ) else 0) ≤ ∑ x, ∑ y, h (f x) (f y) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : G.Adj x y ∧ pentagonColor r (f x) = pentagonColor r (f y)
      · have hc := (pentagonColor_eq_of_adj r (f x) (f y) (hf x y hxy.1)).mp hxy.2
        rw [if_pos hxy]
        rcases hc with hc | hc <;> simp [h, hc]
      · simp [hxy]
    _ = 2 * (w r * w (r + 1)) := by
      rw [sum_matrix_fiberCount]
      change (∑ i, ∑ j, w i * w j * h i j) = _
      have one (a b : Fin 5) :
          (∑ i, ∑ j, w i * w j * (if i = a ∧ j = b then 1 else 0)) = w a * w b := by
        calc
          (∑ i, ∑ j, w i * w j * (if i = a ∧ j = b then 1 else 0)) =
              ∑ i, if i = a then w i * w b else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i = a <;> simp [hi, mul_ite]
          _ = _ := by simp
      simp_rw [h, Nat.mul_add, Finset.sum_add_distrib]
      rw [one, one, two_mul, Nat.mul_comm (w (r + 1))]
    _ ≤ 2 * (width ^ 2 / 4) := by omega

/-- A graph of order at most 25 with a pentagon homomorphism has a cut losing
at most 25 edges. -/
theorem exists_cut_of_pentagon_map_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (hv : Fintype.card V ≤ 25) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 50 :=
  exists_cut_of_pentagon_map_width G f hf 10 (by omega)

theorem exists_cut_of_pentagon_map_card22 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (hv : Fintype.card V ≤ 22) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 :=
  exists_cut_of_pentagon_map_width G f hf 8 (by omega)

end

end Erdos23Catalogue
