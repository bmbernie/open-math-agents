import FlagReplayGramHalf
import FlagReplayCoreProof
import Mathlib.Tactic.Tauto

namespace Erdos23Enumeration

open Finset

private theorem pairUnion_card (a b : Fin h × Fin h) :
    Erd23Core.pairUnion a b = (({a.1, a.2} : Finset (Fin h)) ∪ {b.1, b.2}).card := by
  have hs : ({a.1, a.2} : Finset (Fin h)) ∪ {b.1, b.2} = insert a.1 (insert a.2 {b.1, b.2}) := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [hs]
  simp only [Erd23Core.pairUnion, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton]
  split_ifs <;> omega

private theorem pairUnion_comm (a b : Fin h × Fin h) :
    Erd23Core.pairUnion a b = Erd23Core.pairUnion b a := by
  rw [pairUnion_card, pairUnion_card, union_comm]

private theorem halfWeighted_sum (key : α → α → β) (weight : α → α → ℤ)
    (f : β → ℤ) (xs : List α)
    (symm : ∀ a b, weight a b * f (key a b) = weight b a * f (key b a)) :
    ((Erd23Core.halfWeighted key weight xs).map fun (k,w) => w * f k).sum =
      (xs.map fun a => (xs.map fun b => weight a b * f (key a b)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Erd23Core.halfWeighted, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, ih]
    have leftSwap : (xs.map fun b => weight b a * f (key b a)).sum =
        (xs.map fun b => weight a b * f (key a b)).sum := by
      exact congrArg List.sum (List.map_congr_left fun b _ => symm b a)
    have addSplit : (xs.map fun b => weight b a * f (key b a) +
          (xs.map fun x => weight b x * f (key b x)).sum).sum =
        (xs.map fun b => weight b a * f (key b a)).sum +
          (xs.map fun b => (xs.map fun x => weight b x * f (key b x)).sum).sum := by
      exact List.sum_map_add
    rw [addSplit, leftSwap]
    simp only [two_mul, Int.add_mul, List.sum_map_add]
    ac_rfl

private theorem canonicalMomentPair_score (coeff : ℕ → ℕ → ℤ)
    (sym : ∀ a b, coeff a b = coeff b a) (a b : ℕ) :
    (let (x,y) := Erd23Core.canonicalMomentPair a b; coeff x y) = coeff a b := by
  unfold Erd23Core.canonicalMomentPair
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba]
    exact sym b a

theorem core_halfOrbitGramRoots (n : ℕ) (B : AdjMatrix h) (k : ℕ) (reps : List (List (Fin h)))
    (coeff : ℕ → ℕ → ℤ) (sym : ∀ a b, coeff a b = coeff b a) :
    Erd23Core.halfOrbitGramRoots n B k reps coeff = Erd23Core.orbitGramRoots n B k reps coeff := by
  unfold Erd23Core.halfOrbitGramRoots Erd23Core.orbitGramRoots
  simp only [weightedScore_asSum, List.map_flatMap, List.map_map]
  apply congrArg (fun s : ℤ => (Erd23Core.descFactorial (h-(k+4)) (h-(k+4)) : ℤ) * (4*s))
  simp only [List.flatMap, List.sum_flatten, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  let f (p : ℕ × ℕ) : ℤ := coeff p.1 p.2
  change ((Erd23Core.halfWeighted (fun a b => Erd23Core.canonicalMomentPair a.2 b.2)
    (fun a b => Erd23Core.pairFactor n h root.length 2 (Erd23Core.pairUnion a.1 b.1))
    (Erd23Core.gramPairBank B root)).map fun (x,w) => w * f x).sum = _
  rw [halfWeighted_sum _ _ f]
  · simp only [f, canonicalMomentPair_score coeff sym]
    have bank : Erd23Core.twoKeys B root = (Erd23Core.gramPairBank B root).flatMap
        (fun a => (Erd23Core.gramPairBank B root).map fun b =>
          (a.2,b.2,Erd23Core.pairUnion a.1 b.1)) := rfl
    rw [bank, List.map_flatMap]
    simp only [List.flatMap, List.sum_flatten, List.map_map, Function.comp_def]
  · intro a b
    rw [pairUnion_comm a.1 b.1]
    simp only [f, canonicalMomentPair_score coeff sym, sym a.2 b.2]

theorem core_denseCoeff_symm (d size : ℕ) (vectors : List (ℕ × Array ℤ)) (ranks : Array ℕ)
    (a b : ℕ) : Erd23Core.denseCoefficient d size vectors ranks a b =
      Erd23Core.denseCoefficient d size vectors ranks b a := by
  unfold Erd23Core.denseCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w,v⟩ _
  simp only
  ring

theorem core_orbitCoeff_symm (autos : List (List (Fin k))) (coeff : ℕ → ℕ → ℤ)
    (sym : ∀ a b, coeff a b = coeff b a) (a b : ℕ) :
    Erd23Core.orbitCoefficient autos coeff a b = Erd23Core.orbitCoefficient autos coeff b a := by
  unfold Erd23Core.orbitCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact sym _ _

end Erdos23Enumeration




