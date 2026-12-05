import PentagonTwoArithmetic
import Erdos23N5Reduction

/-! A cut for graphs that map to a pentagon after deleting two vertices. -/

namespace Erdos23PentagonTwo

open Finset SimpleGraph
open scoped Classical

def Arithmetic : Prop :=
  ∀ (a t u : Row) (e : ℕ), (∑ i, a i) = 23 → t ≤ a → u ≤ a → e ≤ 1 →
    (∑ i, t i) + e ≤ 11 → (∑ i, u i) + e ≤ 11 →
    (e = 1 → ∀ i, t i + u i ≤ a i) → good a t u e

private def paint (i j : Fin 5) : Bool := decide (j = i ∨ j = i + 1 ∨ j = i + 3)

private theorem both_colors (i j : Fin 5) (b : Bool) :
    (if b = paint i j then (1 : ℕ) else 0) =
      if b then
        (if j = i then 1 else 0) + (if j = i + 1 then 1 else 0) +
          (if j = i + 3 then 1 else 0)
      else (if j = i + 2 then 1 else 0) + (if j = i + 4 then 1 else 0) := by
  revert i j b
  decide

theorem cut (arith : Arithmetic) (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    [DecidableRel G.Adj] (x y : Fin 25) (hxy : x ≠ y) (dx : G.degree x ≤ 11)
    (dy : G.degree y ≤ 11) (g : Fin 25 → Fin 5)
    (hom : ∀ v w, v ≠ x → v ≠ y → w ≠ x → w ≠ y →
      G.Adj v w → g v + 1 = g w ∨ g w + 1 = g v) :
    ∃ f : Fin 25 → Bool, (∑ v, ∑ w, if G.Adj v w ∧ f v = f w then 1 else 0) ≤ (50 : ℕ) := by
  let W := ((univ : Finset (Fin 25)).erase x).erase y
  have hy : y ∈ ((univ : Finset (Fin 25)).erase x) := by simp [hxy.symm]
  have memW (v : Fin 25) : v ∈ W ↔ v ≠ x ∧ v ≠ y := by
    simp [W, and_comm]
  let tag (i : Fin 5) (v : Fin 25) : ℕ := if g v = i then 1 else 0
  let nbr (z : Fin 25) (i : Fin 5) (v : Fin 25) : ℕ :=
    if G.Adj z v then tag i v else 0
  let size (i : Fin 5) := ∑ v ∈ W, tag i v
  let count (z : Fin 25) (i : Fin 5) := ∑ v ∈ W, nbr z i v
  let edge := if G.Adj x y then (1 : ℕ) else 0
  have total : ∑ i, size i = 23 := by
    dsimp [size]
    rw [sum_comm]
    simp [tag, W, Finset.card_erase_of_mem hy]
  have sub (z i v) : nbr z i v ≤ tag i v := by
    by_cases h : G.Adj z v <;> simp [nbr, h]
  have count_le (z : Fin 25) : count z ≤ size :=
    fun i => sum_le_sum fun v _ => sub z i v
  have count_sum (z : Fin 25) : ∑ i, count z i = ∑ v ∈ W, if G.Adj z v then 1 else 0 := by
    dsimp [count]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases h : G.Adj z v <;> simp [nbr, h, tag]
  have budget_eq (z : Fin 25) : G.degree z =
      (∑ i, count z i) + (if G.Adj z x then 1 else 0) + (if G.Adj z y then 1 else 0) := by
    have dh : G.degree z = ∑ v : Fin 25, if G.Adj z v then 1 else 0 := by
      rw [← card_neighborFinset_eq_degree, neighborFinset, ← sum_filter]
      simp
    rw [dh, count_sum]
    have h1 := sum_erase_add (s := (univ : Finset (Fin 25)))
      (fun v => if G.Adj z v then (1 : ℕ) else 0) (mem_univ x)
    have h2 := sum_erase_add _ (fun v => if G.Adj z v then (1 : ℕ) else 0) hy
    dsimp [W]
    omega
  have xBudget : (∑ i, count x i) + edge ≤ 11 := by
    have h := budget_eq x
    simp only [G.irrefl, ↓reduceIte, add_zero] at h
    simpa [edge, ← h] using dx
  have yBudget : (∑ i, count y i) + edge ≤ 11 := by
    have h := budget_eq y
    simp only [G.irrefl, ↓reduceIte, add_zero, G.adj_comm y x] at h
    simpa [edge, ← h] using dy
  have disjoint_count (he : edge = 1) (i : Fin 5) : count x i + count y i ≤ size i := by
    have ha : G.Adj x y := by by_contra hn; simp [edge, hn] at he
    simp only [count, size, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have htri : ¬ (G.Adj x v ∧ G.Adj y v) := fun hh =>
      tri _ (is3Clique_triple_iff.mpr ⟨ha, hh.1, hh.2⟩)
    by_cases hx : G.Adj x v
    · simp [nbr, hx, show ¬ G.Adj y v from fun hh => htri ⟨hx, hh⟩]
    · exact (by simpa [nbr, hx] using sub y i v)
  have edge_le : edge ≤ 1 := by by_cases h : G.Adj x y <;> simp [edge, h]
  obtain ⟨i, small⟩ := arith size (count x) (count y) edge total (count_le x) (count_le y)
    edge_le xBudget yBudget disjoint_count
  let col (v : Fin 25) := paint i (g v)
  let mono (v w : Fin 25) : ℕ := if G.Adj v w ∧ col v = col w then 1 else 0
  have onlyPair : ∀ i j k : Fin 5, (j + 1 = k ∨ k + 1 = j) → paint i j = paint i k →
      (j = i ∧ k = i + 1) ∨ (j = i + 1 ∧ k = i) := by decide
  have prod_sum (f p : Fin 25 → ℕ) :
      (∑ v ∈ W, ∑ w ∈ W, f v * p w) = (∑ v ∈ W, f v) * (∑ w ∈ W, p w) := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
  have core (z : Fin 25) :
      (∑ v ∈ W, ∑ w ∈ W, mono v w) + 2 * (count z i * count z (i + 1)) ≤
        2 * (size i * size (i + 1)) := by
    have bound (v) (hv : v ∈ W) (w) (hw : w ∈ W) :
        mono v w + (nbr z i v * nbr z (i + 1) w + nbr z (i + 1) v * nbr z i w) ≤
          tag i v * tag (i + 1) w + tag (i + 1) v * tag i w := by
      by_cases h : G.Adj v w ∧ col v = col w
      · have hn : ¬ (G.Adj z v ∧ G.Adj z w) := fun q =>
          tri _ (is3Clique_triple_iff.mpr ⟨q.1, q.2, h.1⟩)
        have vanish (j k : Fin 5) : nbr z j v * nbr z k w = 0 := by
          by_cases hz : G.Adj z v
          · simp [nbr, hz, show ¬ G.Adj z w from fun hh => hn ⟨hz, hh⟩]
          · simp [nbr, hz]
        rw [vanish, vanish]
        have vv := (memW v).mp hv
        have ww := (memW w).mp hw
        rcases onlyPair i _ _ (hom v w vv.1 vv.2 ww.1 ww.2 h.1) h.2 with hh | hh <;>
          simp [mono, h, tag, hh.1, hh.2]
      · simp only [mono, if_neg h, zero_add]
        exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
    have h := sum_le_sum (s := W) fun v hv => sum_le_sum fun w hw => bound v hv w hw
    simp only [sum_add_distrib, prod_sum] at h
    dsimp [count, size]
    rw [Nat.mul_comm (∑ v ∈ W, nbr z (i + 1) v) (∑ v ∈ W, nbr z i v),
      Nat.mul_comm (∑ v ∈ W, tag (i + 1) v) (∑ v ∈ W, tag i v)] at h
    omega
  have core_max :
      (∑ v ∈ W, ∑ w ∈ W, mono v w) +
          2 * max (count x i * count x (i + 1)) (count y i * count y (i + 1)) ≤
        2 * (size i * size (i + 1)) := by
    rcases le_total (count x i * count x (i + 1)) (count y i * count y (i + 1)) with h | h
    · simpa only [max_eq_right h] using core y
    · simpa only [max_eq_left h] using core x
  let added (z : Fin 25) (b : Bool) := ∑ v ∈ W, if G.Adj z v ∧ b = col v then (1 : ℕ) else 0
  have added_cost (z : Fin 25) (b : Bool) :
      added z b = if b then red (count z) i else blue (count z) i := by
    cases b
    · simp only [added, blue, count, Bool.false_eq_true, ↓reduceIte, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases h : G.Adj z v
      · simpa [h, nbr, tag, col] using both_colors i (g v) false
      · simp [h, nbr]
    · simp only [added, red, count, ↓reduceIte, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases h : G.Adj z v
      · simpa [h, nbr, tag, col] using both_colors i (g v) true
      · simp [h, nbr]
  have min_cost (z : Fin 25) : ∃ b, added z b = cost (count z) i := by
    rcases le_total (red (count z) i) (blue (count z) i) with h | h
    · exact ⟨true, by rw [added_cost]; simp [cost, min_eq_left h]⟩
    · exact ⟨false, by rw [added_cost]; simp [cost, min_eq_right h]⟩
  obtain ⟨bx, hx⟩ := min_cost x
  obtain ⟨by', hy'⟩ := min_cost y
  let f (v : Fin 25) := if v = x then bx else if v = y then by' else col v
  let w (u v : Fin 25) : ℕ := if G.Adj u v ∧ f u = f v then 1 else 0
  have sy (u v : Fin 25) : w u v = w v u := by simp [w, G.adj_comm u v, eq_comm]
  have diag (v : Fin 25) : w v v = 0 := by simp [w]
  have keep (u) (hu : u ∈ W) (v) (hv : v ∈ W) : w u v = mono u v := by
    obtain ⟨hux, huy⟩ := (memW u).mp hu
    obtain ⟨hvx, hvy⟩ := (memW v).mp hv
    simp [w, mono, f, hux, huy, hvx, hvy]
  have keep_sum : (∑ u ∈ W, ∑ v ∈ W, w u v) = ∑ u ∈ W, ∑ v ∈ W, mono u v :=
    sum_congr rfl fun u hu => sum_congr rfl fun v hv => keep u hu v hv
  have xrow : (∑ v ∈ W, w x v) = added x bx := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨hvx, hvy⟩ := (memW v).mp hv
    simp [w, f, hvx, hvy]
  have yrow : (∑ v ∈ W, w y v) = added y by' := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨hvx, hvy⟩ := (memW v).mp hv
    simp [w, f, hxy.symm, hvx, hvy]
  have edge_bound : w x y ≤ edge := by
    by_cases haa : G.Adj x y <;> by_cases heq : f x = f y <;> simp [w, edge, haa, heq]
  have parts := N5Reduction.decompose w sy diag univ (mem_univ x)
  have parts' := N5Reduction.decompose w sy diag _ hy
  have remainder := sum_erase_add _ (w x) hy
  change (∑ v ∈ W, w x v) + w x y = ∑ v ∈ univ.erase x, w x v at remainder
  change (∑ u, ∑ v, w u v) =
    (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, w u v) +
      2 * (∑ v ∈ univ.erase x, w x v) at parts
  change (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, w u v) =
    (∑ u ∈ W, ∑ v ∈ W, w u v) + 2 * (∑ u ∈ W, w y u) at parts'
  rw [keep_sum, yrow, hy'] at parts'
  rw [xrow, hx] at remainder
  refine ⟨f, ?_⟩
  change (∑ u, ∑ v, w u v) ≤ 50
  omega

end Erdos23PentagonTwo
