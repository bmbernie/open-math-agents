import AndrasfaiWeights
import Mathlib.Tactic.Ring

/-!
Weighted cuts of the eleven-class Andrásfai template. The finite check assigns
class sizes and can stop as soon as a cut works for every completion.
-/

open Finset
open scoped BigOperators

namespace Erdos23Catalogue
namespace ArcEleven

private def base (n : ℕ) : ℕ := max 1 n

private def degreeBound (a b : ℕ) : ℕ := if a = 0 then b else 0

private def pairFree (a b : ℕ) : Prop := a = 0 ∧ b = 0

private instance (a b : ℕ) : Decidable (pairFree a b) := by
  unfold pairFree
  infer_instance

private def jointFree (a : Fin 11 → ℕ) (r : Fin 11) : Prop :=
  pairFree (a (0 + r)) (a (4 + r)) ∨ pairFree (a (5 + r)) (a (9 + r)) ∨
    pairFree (a (5 + r)) (a (10 + r)) ∨ pairFree (a (6 + r)) (a (10 + r))

private instance (a : Fin 11 → ℕ) (r : Fin 11) : Decidable (jointFree a r) := by
  unfold jointFree
  infer_instance

private def maxDegree (a : Fin 11 → ℕ) (r : Fin 11) : ℕ :=
  let b := base ∘ a
  max (degreeBound (a (0 + r)) (b (4 + r))) <|
  max (degreeBound (a (4 + r)) (b (0 + r))) <|
  max (degreeBound (a (5 + r)) (b (9 + r) + b (10 + r))) <|
  max (degreeBound (a (9 + r)) (b (5 + r))) <|
  max (degreeBound (a (6 + r)) (b (10 + r)))
    (degreeBound (a (10 + r)) (b (5 + r) + b (6 + r)))

private def weightedCost (w : Fin 11 → ℕ) (r : Fin 11) : ℕ :=
  w (0 + r) * w (4 + r) + w (5 + r) * w (9 + r) +
    w (5 + r) * w (10 + r) + w (6 + r) * w (10 + r)

private def upperBound (a : Fin 11 → ℕ) (r : Fin 11) (reserve : ℕ) : ℕ :=
  weightedCost (base ∘ a) r + reserve * maxDegree a r +
    if jointFree a r then reserve ^ 2 / 4 else 0

private theorem six_entries_le (e : Fin 11 → ℕ) (r : Fin 11) :
    e (0 + r) + e (4 + r) + e (5 + r) + e (9 + r) + e (6 + r) + e (10 + r) ≤
      ∑ i, e i := by
  have hs := Finset.sum_le_sum_of_subset
    (show ({0, 4, 5, 9, 6, 10} : Finset (Fin 11)) ⊆ univ from subset_univ _)
    (f := fun i => e (i + r))
  have hr : (∑ i, e (i + r)) = ∑ i, e i := Equiv.sum_comp (Equiv.addRight r) e
  rw [hr] at hs
  simpa [Finset.sum_insert, add_assoc, add_left_comm, add_comm] using hs

private theorem upperBound_sound (w a : Fin 11 → ℕ) (r : Fin 11)
    (hpos : ∀ i, 0 < w i) (ha : ∀ i, a i ≠ 0 → a i = w i) :
    weightedCost w r ≤ upperBound a r ((∑ i, w i) - ∑ i, base (a i)) := by
  let b (i : Fin 11) := base (a i)
  let e (i : Fin 11) := w i - b i
  let R := (∑ i, w i) - ∑ i, b i
  let M := maxDegree a r
  have hp (i : Fin 11) : 1 ≤ w i := by have := hpos i; omega
  have hb (i : Fin 11) : b i ≤ w i := by
    by_cases hi : a i = 0
    · simpa [b, base, hi] using hp i
    · simp only [b, base, ha i hi, max_eq_right (hp i), le_refl]
  have hparts (i : Fin 11) : w i = b i + e i := (Nat.add_sub_of_le (hb i)).symm
  have he (i : Fin 11) (hi : a i ≠ 0) : e i = 0 := by
    simp only [e, b, base, ha i hi, max_eq_right (hp i), Nat.sub_self]
  have hsum : ∑ i, e i = R := sum_tsub_distrib _ (fun i _ => hb i)
  have hR := (six_entries_le e r).trans_eq hsum
  have hterm (i : Fin 11) (v : ℕ) (hle : degreeBound (a i) v ≤ M) : e i * v ≤ e i * M := by
    by_cases hi : a i = 0
    · exact Nat.mul_le_mul_left (e i) (by simpa [degreeBound, hi] using hle)
    · simp [he i hi]
  have hl0 := hterm (0 + r) (b (4 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl4 := hterm (4 + r) (b (0 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl5 := hterm (5 + r) (b (9 + r) + b (10 + r))
    (by dsimp [M, maxDegree, b]; omega)
  have hl9 := hterm (9 + r) (b (5 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl6 := hterm (6 + r) (b (10 + r)) (by dsimp [M, maxDegree, b]; omega)
  have hl10 := hterm (10 + r) (b (5 + r) + b (6 + r))
    (by dsimp [M, maxDegree, b]; omega)
  have hlin : e (0 + r) * b (4 + r) + e (4 + r) * b (0 + r) +
      e (5 + r) * (b (9 + r) + b (10 + r)) + e (9 + r) * b (5 + r) +
      e (6 + r) * b (10 + r) + e (10 + r) * (b (5 + r) + b (6 + r)) ≤ R * M := by
    have hh := Nat.mul_le_mul_right M hR
    simp only [add_mul] at hh
    omega
  have hquad : weightedCost e r ≤ if jointFree a r then R ^ 2 / 4 else 0 := by
    by_cases hj : jointFree a r
    · rw [if_pos hj, Nat.le_div_iff_mul_le (by decide)]
      let p := e (0 + r) + e (5 + r) + e (6 + r)
      let q := e (4 + r) + e (9 + r) + e (10 + r)
      have hpq : p + q ≤ R := by dsimp [p, q]; omega
      have hterm : weightedCost e r ≤ p * q := by
        unfold weightedCost p q
        nlinarith
      calc
        weightedCost e r * 4 ≤ p * q * 4 := Nat.mul_le_mul_right 4 hterm
        _ ≤ (p + q) ^ 2 := by simpa only [Nat.mul_comm _ 4, ← Nat.mul_assoc]
          using four_mul_le_sq_add p q
        _ ≤ R ^ 2 := Nat.pow_le_pow_left hpq 2
    · rw [if_neg hj]
      have hz (i j : Fin 11) (h : ¬pairFree (a i) (a j)) : e i * e j = 0 := by
        by_cases hi : a i = 0
        · have hj' : a j ≠ 0 := fun hz => h ⟨hi, hz⟩
          rw [he j hj', mul_zero]
        · rw [he i hi, zero_mul]
      unfold weightedCost
      rw [hz _ _ (fun hh => hj (Or.inl hh)),
        hz _ _ (fun hh => hj (Or.inr (Or.inl hh))),
        hz _ _ (fun hh => hj (Or.inr (Or.inr (Or.inl hh)))),
        hz _ _ (fun hh => hj (Or.inr (Or.inr (Or.inr hh))))]
  change weightedCost w r ≤ weightedCost b r + R * M +
    (if jointFree a r then R ^ 2 / 4 else 0)
  have hdecomp : weightedCost w r = weightedCost b r +
      (e (0 + r) * b (4 + r) + e (4 + r) * b (0 + r) +
        e (5 + r) * (b (9 + r) + b (10 + r)) + e (9 + r) * b (5 + r) +
        e (6 + r) * b (10 + r) + e (10 + r) * (b (5 + r) + b (6 + r))) +
      weightedCost e r := by
    unfold weightedCost
    conv_lhs => simp only [hparts]
    ring
  omega

private def candidateCut (N budget : ℕ) (a : Fin 11 → ℕ) : Bool :=
  (List.finRange 11).any fun r => decide (upperBound a r (N - ∑ i, base (a i)) ≤ budget)

private def check (N budget cap : ℕ) (a : Fin 11 → ℕ) (todo : List (Fin 11)) : Bool :=
  let reserve := N - ∑ i, base (a i)
  if todo.length * cap < reserve then true
  else if candidateCut N budget a then true
  else match todo with
    | [] => false
    | i :: more => (List.range (min reserve cap + 1)).all fun v =>
        check N budget cap (Function.update a i (v + 1)) more
termination_by structural todo

set_option maxHeartbeats 1000000 in
private theorem check_sound (N budget cap : ℕ) (w a : Fin 11 → ℕ) (todo : List (Fin 11))
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i) (hcap : ∀ i, w i ≤ cap + 1)
    (hfix : ∀ i, a i ≠ 0 → a i = w i) (hzero : ∀ i, a i = 0 ↔ i ∈ todo)
    (hnd : todo.Nodup) (hcheck : check N budget cap a todo = true) :
    ∃ r, weightedCost w r ≤ budget := by
  let R := N - ∑ i, base (a i)
  let e (i : Fin 11) := w i - base (a i)
  have hp (i : Fin 11) : 1 ≤ w i := by have := hpos i; omega
  have hb (i : Fin 11) : base (a i) ≤ w i := by
    by_cases hi : a i = 0
    · simpa [base, hi] using hp i
    · simp [base, hfix i hi, max_eq_right (hp i)]
  have he : ∑ i, e i = R := by
    unfold R e
    rw [sum_tsub_distrib _ (fun i _ => hb i), hw]
  have hR : R ≤ todo.length * cap := by
    calc
      R = ∑ i, e i := he.symm
      _ ≤ ∑ i, if i ∈ todo.toFinset then cap else 0 := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : a i = 0
        · simp [List.mem_toFinset, (hzero i).mp hi, e, hi, base]
          have := hcap i
          omega
        · simp [e, base, hfix i hi, max_eq_right (hp i)]
      _ = todo.length * cap := by
        rw [← sum_filter]
        have hf : (univ.filter fun i => i ∈ todo.toFinset) = todo.toFinset := by
          ext i
          simp
        rw [hf, sum_const, Nat.nsmul_eq_mul, List.toFinset_card_of_nodup hnd]
  have hex (hc : candidateCut N budget a = true) : ∃ r, weightedCost w r ≤ budget := by
    obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hc
    have hu := upperBound_sound w a r hpos hfix
    rw [hw] at hu
    exact ⟨r, hu.trans (of_decide_eq_true hr)⟩
  by_cases hc : candidateCut N budget a = true
  · exact hex hc
  have hrec := hcheck
  rw [check.eq_def, if_neg (Nat.not_lt_of_ge hR), if_neg hc] at hrec
  cases todo with
  | nil => simp at hrec
  | cons i more =>
    have haz : a i = 0 := (hzero i).mpr (by simp)
    have hiR : w i - 1 ≤ R := by
      rw [← he]
      have hh := single_le_sum (s := (univ : Finset (Fin 11))) (f := e)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [e, haz, base] using hh
    have hv : w i - 1 ∈ List.range (min R cap + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le (le_min hiR (by have := hcap i; omega)))
    have hchild := List.all_eq_true.mp hrec _ hv
    rw [Nat.sub_add_cancel (hpos i)] at hchild
    have hno : i ∉ more := (List.nodup_cons.mp hnd).1
    refine check_sound N budget cap w (Function.update a i (w i)) more hw hpos hcap ?_ ?_
      (List.nodup_cons.mp hnd).2 hchild
    · intro j hj
      by_cases hij : j = i
      · simp [hij]
      · simp only [Function.update_of_ne hij] at hj ⊢
        exact hfix j hj
    · intro j
      by_cases hij : j = i
      · simp [hij, (hpos i).ne', hno]
      · simp [hzero, hij]
termination_by todo.length

private def remainingClasses : List (Fin 11) := [4, 5, 6, 9, 10, 1, 2, 3, 7, 8]

private def checkTop (N budget cap : ℕ) : Bool :=
  check N budget cap (fun i => if i = 0 then cap + 1 else 0) remainingClasses

private theorem remainingClasses_correct : remainingClasses.Nodup ∧
    ∀ i : Fin 11, i ≠ 0 ↔ i ∈ remainingClasses := by decide +kernel

set_option maxHeartbeats 1000000 in
private theorem exists_cut_of_checkedTop (N budget : ℕ) (w : Fin 11 → ℕ)
    (hw : ∑ i, w i = N) (hpos : ∀ i, 0 < w i)
    (hcheck : ∀ cap ≤ N - 11, checkTop N budget cap = true) :
    ∃ r, andArcLoss (k := 1) w r ≤ budget := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (univ : Finset (Fin 11)) w univ_nonempty
  let u (i : Fin 11) := w (i + t)
  let cap := u 0 - 1
  have ht0 : w t = u 0 := by simp [u]
  have hcap (i : Fin 11) : u i ≤ cap + 1 := by
    have hp := hpos t
    have hmax := ht (i + t) (mem_univ _)
    change u i ≤ w t at hmax
    omega
  have hu : ∑ i, u i = N := (Equiv.sum_comp (Equiv.addRight t) w).trans hw
  have hcapN : cap ≤ N - 11 := by
    calc
      cap ≤ ∑ i, (u i - 1) := single_le_sum (s := (univ : Finset (Fin 11)))
        (f := fun i => u i - 1) (fun _ _ => Nat.zero_le _) (mem_univ 0)
      _ = N - 11 := by
        rw [sum_tsub_distrib _ (fun i _ => hpos (i + t))]
        simp [hu]
  let a (i : Fin 11) := if i = 0 then cap + 1 else 0
  have ha (i : Fin 11) (hi : a i ≠ 0) : a i = u i := by
    have h0 : i = 0 := by by_contra hn; simp [a, hn] at hi
    subst i
    have hp := hpos t
    simp only [a, if_pos rfl, cap]
    omega
  have hz (i : Fin 11) : a i = 0 ↔ i ∈ remainingClasses := by
    rw [← remainingClasses_correct.2]
    by_cases hi : i = 0 <;> simp [a, hi]
  obtain ⟨r, hr⟩ := check_sound N budget cap u a remainingClasses hu (fun i => hpos (i + t))
    hcap ha hz remainingClasses_correct.1 (hcheck cap hcapN)
  refine ⟨r + t, ?_⟩
  calc
    andArcLoss (k := 1) w (r + t) = weightedCost w (r + t) :=
      andArcLoss_eleven_formula w (r + t)
    _ ≤ budget := by simpa only [weightedCost, u, add_assoc] using hr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checked23 (cap : Fin 13) : checkTop 23 19 cap.val = true := by
  fin_cases cap <;> decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checked25 (cap : Fin 15) : checkTop 25 25 cap.val = true := by
  fin_cases cap <;> decide +kernel

theorem andArcLoss_eleven_fin23 (w : Fin 11 → ℕ) (hw : ∑ i, w i = 23)
    (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss (k := 1) w r ≤ 19 :=
  exists_cut_of_checkedTop 23 19 w hw hpos
    (fun cap hc => checked23 ⟨cap, by omega⟩)

theorem andArcLoss_eleven_fin25 (w : Fin 11 → ℕ) (hw : ∑ i, w i = 25)
    (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss (k := 1) w r ≤ 25 :=
  exists_cut_of_checkedTop 25 25 w hw hpos
    (fun cap hc => checked25 ⟨cap, by omega⟩)

end ArcEleven
end Erdos23Catalogue
