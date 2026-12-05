import FlagReplayQuadraticLive
import FlagReplayGramHalfProof
import Mathlib.Algebra.BigOperators.Ring.List

namespace Erdos23Enumeration

open Finset

private theorem square_list_sum (xs : List α) (f : α → ℤ) :
    Erd23Core.sq (xs.map f).sum =
      (xs.map fun a => (xs.map fun b => f a * f b).sum).sum := by
  simp only [Erd23Core.sq, List.sum_map_mul_left, List.sum_map_mul_right]

private theorem sum_lists_comm (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

private theorem pairUnion_as_card (a b : Fin h × Fin h) :
    Erd23Core.pairUnion a b = (({a.1, a.2} : Finset (Fin h)) ∪ {b.1,b.2}).card := by
  have eq : ({a.1,a.2} : Finset (Fin h)) ∪ {b.1,b.2} = insert a.1 (insert a.2 {b.1,b.2}) := by
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  rw [eq]
  simp only [Erd23Core.pairUnion, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
  split_ifs <;> omega

private theorem common_sum (a b : (Fin h × Fin h) × ℤ)
    (ha : a.1.1 ≠ a.1.2) (hb : b.1.1 ≠ b.1.2) :
    ((List.finRange h).map fun x => Erd23Core.hitWeight x a * Erd23Core.hitWeight x b).sum =
      (4 - Erd23Core.pairUnion a.1 b.1 : ℤ) * (a.2*b.2) := by
  let S : Finset (Fin h) := {a.1.1,a.1.2}
  let T : Finset (Fin h) := {b.1.1,b.1.2}
  have hST : (List.finRange h).toFinset = (univ : Finset (Fin h)) := by ext x; simp
  rw [← List.sum_toFinset _ (List.nodup_finRange h), hST]
  have terms (x : Fin h) :
      Erd23Core.hitWeight x a * Erd23Core.hitWeight x b =
        if x ∈ S ∩ T then a.2*b.2 else 0 := by
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;>
      simp_all [S,T,Erd23Core.hitWeight,Erd23Core.hitBoth]
  simp only [terms, ← Finset.sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, Finset.sum_const, nsmul_eq_mul]
  have counts := Finset.card_union_add_card_inter S T
  rw [← pairUnion_as_card] at counts
  have hS : S.card = 2 := card_pair_eq_two_iff.mpr ha
  have hT : T.card = 2 := card_pair_eq_two_iff.mpr hb
  have value : ((S ∩ T).card : ℤ) = 4 - Erd23Core.pairUnion a.1 b.1 := by omega
  rw [value]

private theorem single_diag (bank : List (α × ℤ)) (unique : (bank.map Prod.fst).Nodup)
    (a : α × ℤ) (member : a ∈ bank) [DecidableEq α] :
    (bank.map fun b => if a.1 = b.1 then a.2*b.2 else 0).sum = a.2*a.2 := by
  induction bank with
  | nil => simp at member
  | cons b tail ih =>
    have ⟨fresh,tailOK⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | rest
    · have each (x : α × ℤ) (hx : x ∈ tail) : a.1 ≠ x.1 := by
        intro e
        exact fresh (List.mem_map.mpr ⟨x,hx,e.symm⟩)
      simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have tailZero : (tail.map fun x : α × ℤ => if a.1 = x.1 then a.2*x.2 else 0).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => (0 : ℤ))
          (fun x hx => by simp [each x hx])]
        simp
      simp [tailZero]
    · have diff : a.1 ≠ b.1 := by
        intro e
        exact fresh (List.mem_map.mpr ⟨a,rest,e⟩)
      simp [diff, ih tailOK rest]

private theorem union2_iff (a b : Fin h × Fin h)
    (ha : a.1 < a.2) (hb : b.1 < b.2) :
    Erd23Core.pairUnion a b = 2 ↔ a = b := by
  constructor
  · intro h
    have h₂ : a.2 = b.1 ∨ a.2 = b.2 := by
      by_contra hh
      unfold Erd23Core.pairUnion at h
      simp [hh,ne_of_lt hb] at h
      split_ifs at h <;> omega
    have h₁ : a.1 = b.1 ∨ a.1 = b.2 := by
      by_contra hh
      unfold Erd23Core.pairUnion at h
      have hn : ¬(a.1 = a.2 ∨ a.1 = b.1 ∨ a.1 = b.2) := by simpa [ne_of_lt ha] using hh
      simp [hn,h₂,ne_of_lt hb] at h
    rcases h₁ with ha1|ha1 <;> rcases h₂ with ha2|ha2
    · exact False.elim (ha.ne (ha1.trans ha2.symm))
    · exact Prod.ext ha1 ha2
    · exact False.elim (ha.asymm (ha2.trans_lt (hb.trans_eq ha1.symm)))
    · exact False.elim (ha.ne (ha1.trans ha2.symm))
  · rintro rfl
    simp [Erd23Core.pairUnion,ne_of_lt ha]

theorem gramSquareBank_eq (bank : List ((Fin h × Fin h) × ℤ))
    (ordered : ∀ a ∈ bank, a.1.1 < a.1.2) (unique : (bank.map Prod.fst).Nodup)
    (factor : ℕ → ℤ) :
    Erd23Core.gramSquareBank bank (factor 2) (factor 3) (factor 4) =
      (bank.map fun a => (bank.map fun b =>
        factor (Erd23Core.pairUnion a.1 b.1) * (a.2*b.2)).sum).sum := by
  unfold Erd23Core.gramSquareBank
  have intersect :
      ((List.finRange h).map fun x => Erd23Core.sq (bank.map (Erd23Core.hitWeight x)).sum).sum =
        (bank.map fun a => (bank.map fun b => (4-Erd23Core.pairUnion a.1 b.1 : ℤ)*(a.2*b.2)).sum).sum := by
    simp only [square_list_sum]
    rw [sum_lists_comm (List.finRange h) bank]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [sum_lists_comm (List.finRange h) bank]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    exact common_sum a b (ordered a ha).ne (ordered b hb).ne
  have diagonal : (bank.map fun a => Erd23Core.sq a.2).sum =
      (bank.map fun a => (bank.map fun b => if a.1=b.1 then a.2*b.2 else 0).sum).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    exact (single_diag bank unique a ha).symm
  rw [square_list_sum,intersect,diagonal]
  simp only [← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  try simp only [← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have positions : Erd23Core.pairUnion a.1 b.1 = 2 ∨ Erd23Core.pairUnion a.1 b.1 = 3 ∨
      Erd23Core.pairUnion a.1 b.1 = 4 := by
    unfold Erd23Core.pairUnion
    simp only [(ordered b hb).ne, if_false]
    split_ifs <;> omega
  rcases positions with h₂|h₃|h₄
  · rw [h₂, if_pos ((union2_iff _ _ (ordered a ha) (ordered b hb)).mp h₂)]
    push_cast
    ring
  · have hn : a.1 ≠ b.1 := by
      intro e
      have same := (union2_iff _ _ (ordered a ha) (ordered b hb)).mpr e
      omega
    rw [h₃,if_neg hn]
    push_cast
    ring
  · have hn : a.1 ≠ b.1 := by
      intro e
      have same := (union2_iff _ _ (ordered a ha) (ordered b hb)).mpr e
      omega
    rw [h₄,if_neg hn]
    push_cast
    ring

theorem core_gramSquareRoot_eq (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (d size : ℕ) (rows : List (ℕ × Array ℤ)) (ranks : Array ℕ) :
    Erd23Core.gramSquareRoot n B root d size rows ranks =
      ((Erd23Core.gramPairBank B root).map fun a =>
        ((Erd23Core.gramPairBank B root).map fun b =>
          Erd23Core.pairFactor n h root.length 2 (Erd23Core.pairUnion a.1 b.1) *
            Erd23Core.denseCoefficient d size rows ranks a.2 b.2).sum).sum := by
  let bank := Erd23Core.gramPairBank B root
  let weight (v : Array ℤ) (p : (Fin h × Fin h) × ℕ) :=
    Erd23Core.indexedFlagValue d size v ranks p.2
  let factor (a b : (Fin h × Fin h) × ℕ) :=
    Erd23Core.pairFactor n h root.length 2 (Erd23Core.pairUnion a.1 b.1)
  unfold Erd23Core.gramSquareRoot
  have term (row : ℕ × Array ℤ) :
      (row.1 : ℤ) * Erd23Core.gramSquareBank
        (bank.map fun p => (p.1,weight row.2 p))
        (Erd23Core.pairFactor n h root.length 2 2)
        (Erd23Core.pairFactor n h root.length 2 3)
        (Erd23Core.pairFactor n h root.length 2 4) =
      (bank.map fun a => (bank.map fun b => factor a b *
        ((row.1 : ℤ) * weight row.2 a * weight row.2 b)).sum).sum := by
    have increasing (a : (Fin h × Fin h) × ℤ)
        (mem : a ∈ bank.map fun p => (p.1,weight row.2 p)) : a.1.1 < a.1.2 := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact core_gramPairBank_ordered B root p hp
    have unique : ((bank.map fun p => (p.1,weight row.2 p)).map Prod.fst).Nodup := by
      simpa only [List.map_map,Function.comp_def] using core_gramPairBank_nodup B root
    rw [gramSquareBank_eq _ increasing unique]
    simp only [List.map_map, Function.comp_def, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    change (row.1 : ℤ) * (factor a b * (weight row.2 a * weight row.2 b)) =
      factor a b * ((row.1 : ℤ) * weight row.2 a * weight row.2 b)
    ring
  change (rows.map fun row => (row.1 : ℤ) * _ ).sum = _
  have terms := congrArg List.sum
    (List.map_congr_left (l := rows) (fun row _ => term row))
  erw [terms, sum_lists_comm rows bank]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [sum_lists_comm rows bank]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [List.sum_map_mul_left]
  rfl

theorem core_gramSquareScore_eq (n : ℕ) (B : AdjMatrix h) (sym : Symmetric B)
    (k size : ℕ) (reps : List (List (Fin h))) (autos : List (List (Fin k)))
    (rows : List (ℕ × Array ℤ)) (ranks : Array ℕ)
    (correctSizes : ∀ root ∈ reps, root.length = k) :
    Erd23Core.gramSquareScore n B k (2^(2*k+1)) size autos.length reps rows ranks =
      Erd23Core.orbitGramRoots n B k reps (Erd23Core.shortcutOrbit (2^(2*k+1)) autos
        (Erd23Core.denseCoefficient (2^(2*k+1)) size rows ranks)) := by
  let d := 2^(2*k+1)
  let c := Erd23Core.denseCoefficient d size rows ranks
  let f (root : List (Fin h))
      (p q : (Fin h × Fin h) × ℕ) := Erd23Core.pairFactor n h root.length 2 (Erd23Core.pairUnion p.1 q.1)
  let evaluator := Erd23Core.shortcutOrbit d autos c
  have perRoot (root : List (Fin h)) (hr : root ∈ reps) :
      ((Erd23Core.gramPairBank B root).map fun a => ((Erd23Core.gramPairBank B root).map fun b =>
        f root a b * evaluator a.2 b.2).sum).sum =
      (autos.length : ℤ) * Erd23Core.gramSquareRoot n B root d size rows ranks := by
    rw [core_gramSquareRoot_eq, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have live (a : (Fin h × Fin h) × ℕ) (mem : a ∈ Erd23Core.gramPairBank B root) :
        Erd23Core.liveCode k d a.2 = true := by
      obtain ⟨pair,_,rfl⟩ := List.mem_map.mp mem
      exact core_pairCode_live B sym root k (correctSizes root hr) pair
    change f root a b * evaluator a.2 b.2 = (autos.length : ℤ) * (f root a b * c a.2 b.2)
    simp only [evaluator,Erd23Core.shortcutOrbit,live a ha,live b hb,Bool.true_and,↓reduceIte]
    ring
  have tiles (root : List (Fin h)) :
      (Erd23Core.twoKeys B root).map (fun (a,b,u) => Erd23Core.pairFactor n h root.length 2 u * evaluator a b) =
        (Erd23Core.gramPairBank B root).flatMap fun a =>
          (Erd23Core.gramPairBank B root).map fun b => f root a b * evaluator a.2 b.2 := by
    have shape : Erd23Core.twoKeys B root =
        (Erd23Core.gramPairBank B root).flatMap fun a =>
          (Erd23Core.gramPairBank B root).map fun b =>
            (a.2,b.2,Erd23Core.pairUnion a.1 b.1) := rfl
    rw [shape,List.map_flatMap]
    simp only [List.map_map,Function.comp_def,f]
  unfold Erd23Core.gramSquareScore Erd23Core.orbitGramRoots
  change _ = _ * (4 * Erd23Core.weightedScore _ (fun (a,b) => evaluator a b) _ _)
  simp only [weightedScore_asSum, List.map_flatMap, List.map_map]
  simp only [Function.comp_def, tiles]
  simp only [List.flatMap, List.sum_flatten,List.map_map,Function.comp_def]
  have summed := congrArg List.sum (List.map_congr_left (l := reps) (fun root hr => perRoot root hr))
  erw [summed, List.sum_map_mul_left]
  ring

end Erdos23Enumeration



