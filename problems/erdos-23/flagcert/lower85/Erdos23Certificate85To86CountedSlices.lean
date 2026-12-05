import Erdos23Certificate85To86CountedParts
set_option linter.unusedSimpArgs false

namespace Erdos23Certificate85To86Counted
open Erdos23Enumeration
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem sumSlices {α : Type*} (roots : List α) (first : α → Fin 7) (f : α → ℤ) :
    (∑ v, ((roots.filter fun x => first x == v).map f).sum) = (roots.map f).sum := by
  induction roots with
  | nil => simp
  | cons x tl ih =>
    simp only [List.filter_cons, beq_iff_eq, List.map_cons, List.sum_cons]
    have h (v : Fin 7) :
        (List.map f (if first x = v then x :: (List.filter fun u => first u == v) tl
          else (List.filter fun u => first u == v) tl)).sum =
          (if v = first x then f x else 0) + ((tl.filter fun u => first u == v).map f).sum := by
      by_cases hx : v = first x
      · subst v
        simp
      · simp [hx, Ne.symm hx]
    simp_rw [h]
    rw [Finset.sum_add_distrib, ih]
    simp

private def slice (B : AdjMatrix 7) (k word dim : ℕ) [NeZero dim] (table : SparseMomentTable)
    (v : Fin 7) : ℤ :=
  (((compactRootLists B k (matrix k word)).filter fun root => root.headD 0 == v).map fun root =>
    compactMomentTwoTerm 25 B root fun a b =>
      table.coefficient (Fin.ofNat dim a) (Fin.ofNat dim b)).sum

def momentSlice13 (host : ℕ) (v : Fin 7) : ℤ :=
  slice (matrix 7 host) 2 0 32 Erdos23Certificate85To86Optimized.table13 v

theorem sumMomentSlice13 (host : ℕ) : (∑ v, momentSlice13 host v) = scoreOne host 13 := by
  unfold momentSlice13 slice
  rw [sumSlices]
  let B := matrix 7 host
  have cache : ((compactCache B).drop 13).take 1 =
      [⟨group13, compactRootSource B 2 0⟩] := rfl
  change _ = evaluateWithCache B (((compactCache B).drop 13).take 1)
  rw [cache]
  simp only [evaluateWithCache, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change _ = 1 * _
  rw [one_mul]
  rfl

def momentSlice14 (host : ℕ) (v : Fin 7) : ℤ :=
  slice (matrix 7 host) 3 1 128 Erdos23Certificate85To86Optimized.table14 v

theorem sumMomentSlice14 (host : ℕ) : (∑ v, momentSlice14 host v) = scoreOne host 14 := by
  unfold momentSlice14 slice
  rw [sumSlices]
  let B := matrix 7 host
  have cache : ((compactCache B).drop 14).take 1 =
      [⟨group14, compactRootSource B 3 1⟩] := rfl
  change _ = evaluateWithCache B (((compactCache B).drop 14).take 1)
  rw [cache]
  simp only [evaluateWithCache, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change _ = 1 * _
  rw [one_mul]
  rfl

def momentSlice17 (host : ℕ) (v : Fin 7) : ℤ :=
  slice (matrix 7 host) 3 3 128 Erdos23Certificate85To86Optimized.table17 v

theorem sumMomentSlice17 (host : ℕ) : (∑ v, momentSlice17 host v) = scoreOne host 17 := by
  unfold momentSlice17 slice
  rw [sumSlices]
  let B := matrix 7 host
  have cache : ((compactCache B).drop 17).take 1 =
      [⟨group17, compactRootSource B 3 3⟩] := rfl
  change _ = evaluateWithCache B (((compactCache B).drop 17).take 1)
  rw [cache]
  simp only [evaluateWithCache, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change _ = 1 * _
  rw [one_mul]
  rfl

def momentSlice18 (host : ℕ) (v : Fin 7) : ℤ :=
  slice (matrix 7 host) 3 0 128 Erdos23Certificate85To86Optimized.table18 v

theorem sumMomentSlice18 (host : ℕ) : (∑ v, momentSlice18 host v) = scoreOne host 18 := by
  unfold momentSlice18 slice
  rw [sumSlices]
  let B := matrix 7 host
  have cache : ((compactCache B).drop 18).take 1 =
      [⟨group18, compactRootSource B 3 0⟩] := rfl
  change _ = evaluateWithCache B (((compactCache B).drop 18).take 1)
  rw [cache]
  simp only [evaluateWithCache, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change _ = 1 * _
  rw [one_mul]
  rfl


end Erdos23Certificate85To86Counted

