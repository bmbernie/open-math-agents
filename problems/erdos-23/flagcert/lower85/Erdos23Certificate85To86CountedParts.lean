import Erdos23Certificate85To86Counted
import Erdos23Certificate85To86Parts
set_option linter.unusedSimpArgs false

namespace Erdos23Certificate85To86Counted
open Erdos23Enumeration
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def chunk (B : AdjMatrix 7) (i : ℕ) : List (EvaluatedRootCache B 25 85 86) :=
  ((compactCache B).drop (3*i)).take 3

def scoreChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (chunk B i)

theorem sumChunks (word : ℕ) :
  scoreChunk word 0 + scoreChunk word 1 + scoreChunk word 2 + scoreChunk word 3 + scoreChunk word 4 + scoreChunk word 5 + scoreChunk word 6 + scoreChunk word 7 + scoreChunk word 8 = compactScore word := by
  let B := matrix 7 word
  have hs : chunk B 0 ++ chunk B 1 ++ chunk B 2 ++ chunk B 3 ++ chunk B 4 ++ chunk B 5 ++ chunk B 6 ++ chunk B 7 ++ chunk B 8 = compactCache B := rfl
  change _ = evaluateWithCache B (compactCache B)
  rw [← hs]
  simp only [scoreChunk, evaluateWithCache, List.map_append, List.sum_append, B]

theorem negativeEmpty : compactScore 0 < 0 := by
  have same :
      ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) =
      ((Erdos23Certificate85To86Optimized.groups.flatMap RootedRowGroup.plainRows).map
        fun (w, row) => (w, row.graphRow)) := rfl
  rw [compactScore_eq, same, ← Erdos23Certificate85To86Optimized.compactScore_eq]
  exact Erdos23Certificate85To86Optimized.negativeEmpty

def scoreOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((compactCache B).drop i).take 1)

theorem chunk0_eq (w : ℕ) : scoreChunk w 0 = scoreOne w 0 + scoreOne w 1 + scoreOne w 2 := by
  let B := matrix 7 w
  have h : chunk B 0 =
      ((compactCache B).drop 0).take 1 ++ ((compactCache B).drop 1).take 1 ++
        ((compactCache B).drop 2).take 1 := rfl
  change evaluateWithCache B (chunk B 0) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk1_eq (w : ℕ) : scoreChunk w 1 = scoreOne w 3 + scoreOne w 4 + scoreOne w 5 := by
  let B := matrix 7 w
  have h : chunk B 1 =
      ((compactCache B).drop 3).take 1 ++ ((compactCache B).drop 4).take 1 ++
        ((compactCache B).drop 5).take 1 := rfl
  change evaluateWithCache B (chunk B 1) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk2_eq (w : ℕ) : scoreChunk w 2 = scoreOne w 6 + scoreOne w 7 + scoreOne w 8 := by
  let B := matrix 7 w
  have h : chunk B 2 =
      ((compactCache B).drop 6).take 1 ++ ((compactCache B).drop 7).take 1 ++
        ((compactCache B).drop 8).take 1 := rfl
  change evaluateWithCache B (chunk B 2) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk3_eq (w : ℕ) : scoreChunk w 3 = scoreOne w 9 + scoreOne w 10 + scoreOne w 11 := by
  let B := matrix 7 w
  have h : chunk B 3 =
      ((compactCache B).drop 9).take 1 ++ ((compactCache B).drop 10).take 1 ++
        ((compactCache B).drop 11).take 1 := rfl
  change evaluateWithCache B (chunk B 3) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk4_eq (w : ℕ) : scoreChunk w 4 = scoreOne w 12 + scoreOne w 13 + scoreOne w 14 := by
  let B := matrix 7 w
  have h : chunk B 4 =
      ((compactCache B).drop 12).take 1 ++ ((compactCache B).drop 13).take 1 ++
        ((compactCache B).drop 14).take 1 := rfl
  change evaluateWithCache B (chunk B 4) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk5_eq (w : ℕ) : scoreChunk w 5 = scoreOne w 15 + scoreOne w 16 + scoreOne w 17 := by
  let B := matrix 7 w
  have h : chunk B 5 =
      ((compactCache B).drop 15).take 1 ++ ((compactCache B).drop 16).take 1 ++
        ((compactCache B).drop 17).take 1 := rfl
  change evaluateWithCache B (chunk B 5) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk6_eq (w : ℕ) : scoreChunk w 6 = scoreOne w 18 + scoreOne w 19 + scoreOne w 20 := by
  let B := matrix 7 w
  have h : chunk B 6 =
      ((compactCache B).drop 18).take 1 ++ ((compactCache B).drop 19).take 1 ++
        ((compactCache B).drop 20).take 1 := rfl
  change evaluateWithCache B (chunk B 6) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk7_eq (w : ℕ) : scoreChunk w 7 = scoreOne w 21 + scoreOne w 22 + scoreOne w 23 := by
  let B := matrix 7 w
  have h : chunk B 7 =
      ((compactCache B).drop 21).take 1 ++ ((compactCache B).drop 22).take 1 ++
        ((compactCache B).drop 23).take 1 := rfl
  change evaluateWithCache B (chunk B 7) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk8_eq (w : ℕ) : scoreChunk w 8 = scoreOne w 24 + scoreOne w 25 + scoreOne w 26 := by
  let B := matrix 7 w
  have h : chunk B 8 =
      ((compactCache B).drop 24).take 1 ++ ((compactCache B).drop 25).take 1 ++
        ((compactCache B).drop 26).take 1 := rfl
  change evaluateWithCache B (chunk B 8) = _
  rw [h]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]


end Erdos23Certificate85To86Counted
