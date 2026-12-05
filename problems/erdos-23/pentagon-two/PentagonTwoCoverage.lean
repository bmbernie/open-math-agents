import PentagonTwoDeletion
import Mathlib.Tactic.IntervalCases

namespace Erdos23PentagonTwo

open Finset

def rows : List Row :=
  [![4, 5, 4, 5, 5],
   ![4, 5, 5, 4, 5],
   ![3, 6, 4, 4, 6],
   ![4, 4, 4, 4, 7],
   ![4, 4, 4, 5, 6],
   ![4, 4, 4, 6, 5],
   ![4, 4, 4, 7, 4],
   ![4, 4, 5, 4, 6],
   ![4, 4, 5, 5, 5],
   ![4, 4, 5, 6, 4],
   ![4, 4, 6, 4, 5],
   ![4, 4, 6, 5, 4],
   ![4, 4, 7, 4, 4],
   ![4, 5, 4, 4, 6],
   ![4, 5, 4, 6, 4],
   ![4, 5, 5, 5, 4],
   ![4, 5, 6, 4, 4],
   ![4, 6, 4, 4, 5],
   ![4, 6, 4, 5, 4],
   ![4, 6, 5, 4, 4],
   ![4, 7, 4, 4, 4],
   ![3, 5, 3, 5, 7],
   ![3, 5, 3, 6, 6],
   ![3, 5, 3, 7, 5],
   ![3, 5, 4, 4, 7],
   ![3, 5, 4, 5, 6],
   ![3, 5, 4, 6, 5],
   ![3, 5, 5, 3, 7],
   ![3, 5, 5, 4, 6],
   ![3, 5, 5, 5, 5],
   ![3, 5, 6, 3, 6],
   ![3, 5, 6, 4, 5],
   ![3, 5, 7, 3, 5],
   ![3, 6, 3, 5, 6],
   ![3, 6, 3, 6, 5],
   ![3, 6, 4, 5, 5],
   ![3, 6, 5, 3, 6],
   ![3, 6, 5, 4, 5],
   ![3, 6, 6, 3, 5],
   ![3, 7, 3, 5, 5],
   ![3, 7, 4, 4, 5],
   ![3, 7, 5, 3, 5]]

def coveredRow (m : ℕ) : Bool :=
  let r := 23 - 5 * m
  through (fun b =>
    through (fun c =>
      through (fun d =>
        let a : Row := ![m, m + b, m + c, m + d, m + (r - b - c - d)]
        !expensive a || decide (a ∈ rows)) (r - b - c)) (r - b)) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem covered (m : ℕ) (hmin : 3 ≤ m) (hm : m ≤ 4) : coveredRow m = true := by
  interval_cases m <;> decide +kernel

theorem expensive_mem {a : Row} (ha : (∑ i, a i) = 23)
    (hmin : ∀ i, a 0 ≤ a i) (hex : expensive a = true) : a ∈ rows := by
  rw [Fin.sum_univ_five] at ha
  have h1 := hmin 1; have h2 := hmin 2; have h3 := hmin 3; have h4 := hmin 4
  have hex' : ∀ i, 14 < a i * a (i + 1) := of_decide_eq_true hex
  have ha1 := hex' 0
  have ha4 := hex' 4
  have ha2 := hex' 2
  change 14 < a 0 * a 1 at ha1
  change 14 < a 4 * a 0 at ha4
  change 14 < a 2 * a 3 at ha2
  have hm : 3 ≤ a 0 := by
    by_contra! h
    have hc : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 := by omega
    rcases hc with hh | hh | hh
    · simp [hh] at ha1
    · rw [hh, one_mul] at ha1
      rw [hh, mul_one] at ha4
      omega
    · rw [hh] at h2 h3 ha1 ha4 ha
      have lower1 : 8 ≤ a 1 := by omega
      have lower4 : 8 ≤ a 4 := by omega
      have h2' : a 2 ≤ 3 := by omega
      have h3' : a 3 ≤ 3 := by omega
      have hp := Nat.mul_le_mul h2' h3'
      omega
  have hc := covered (a 0) hm (by omega)
  have hb := through_at hc
    (show a 1 - a 0 ≤ 23 - 5 * a 0 by omega)
  have hd := through_at hb
    (show a 2 - a 0 ≤ 23 - 5 * a 0 - (a 1 - a 0) by omega)
  have hf := through_at hd
    (show a 3 - a 0 ≤ 23 - 5 * a 0 - (a 1 - a 0) - (a 2 - a 0) by omega)
  have row : (![a 0, a 0 + (a 1 - a 0), a 0 + (a 2 - a 0), a 0 + (a 3 - a 0),
      a 0 + (23 - 5 * a 0 - (a 1 - a 0) - (a 2 - a 0) - (a 3 - a 0))] : Row) = a := by
    funext i; fin_cases i <;> simp <;> omega
  change (!expensive _ || decide (_ ∈ rows)) = true at hf
  rw [row, hex] at hf
  exact of_decide_eq_true hf

theorem arithmeticOfRows
    (doneRow : ∀ {a : Row}, a ∈ rows → ∀ {e : ℕ}, e ≤ 1 →
      ∃ c : BoxCertificate, c.checkRow a e = true) : Arithmetic := by
  intro a t u e ha ht hu he hdt hdu hdisj
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let b (i : Fin 5) := a (r + i)
  let p (i : Fin 5) := t (r + i)
  let q (i : Fin 5) := u (r + i)
  have invariance (f : Row) : (∑ i, f (r + i)) = ∑ i, f i :=
    Fintype.sum_equiv (Equiv.addLeft r) _ _ (fun _ => rfl)
  have hb : ∑ i, b i = 23 := (invariance a).trans ha
  have hp : (∑ i, p i) + e ≤ 11 := by simpa only [p, invariance] using hdt
  have hq : (∑ i, q i) + e ≤ 11 := by simpa only [q, invariance] using hdu
  have bound : good b p q e := by
    by_cases hh : expensive b = true
    · have hm : ∀ i, b 0 ≤ b i := fun i => by simpa [b] using hr (r + i) (mem_univ _)
      obtain ⟨c, hc⟩ := doneRow (expensive_mem hb hm hh) he
      exact BoxCertificate.good_of_checkRow (fun i => ht (r + i)) (fun i => hu (r + i)) hp hq
        (fun h i => hdisj h (r + i)) hc
    · exact good_of_not_expensive he hp hq (Bool.eq_false_of_not_eq_true hh)
  obtain ⟨i, hi⟩ := bound
  refine ⟨r + i, ?_⟩
  simpa [b, p, q, cost, red, blue, add_assoc] using hi

end Erdos23PentagonTwo
