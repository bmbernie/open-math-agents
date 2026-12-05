import Erdos23Certificate104To104VectorCounted
import Erdos23Certificate104To104VectorEmpty

namespace Erdos23Certificate104To104VectorCounted
open Erdos23Enumeration
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def chunk (B : AdjMatrix 7) (i : ℕ) : List (EvaluatedRootCache B 25 104 104) :=
  ((cachedGroups B).drop (3*i)).take 3

def scoreChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (chunk B i)

def scoreOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((cachedGroups B).drop i).take 1)

theorem sumChunks (word : ℕ) :
  scoreChunk word 0 + scoreChunk word 1 + scoreChunk word 2 + scoreChunk word 3 + scoreChunk word 4 + scoreChunk word 5 + scoreChunk word 6 = computedScore word := by
  let B := matrix 7 word
  have hs : chunk B 0 ++ chunk B 1 ++ chunk B 2 ++ chunk B 3 ++ chunk B 4 ++ chunk B 5 ++ chunk B 6 = cachedGroups B := rfl
  change _ = evaluateWithCache B (cachedGroups B)
  rw [← hs]
  simp only [scoreChunk, evaluateWithCache, List.map_append, List.sum_append, B]

theorem negativeEmpty : computedScore 0 < 0 := by
  rw [computedScore_eq]
  have h := Erdos23Certificate104To104Vector.negativeEmpty
  rw [Erdos23Certificate104To104Vector.computedScore_eq] at h
  have sameRows : ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) =
      ((Erdos23Certificate104To104Vector.groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) := rfl
  rw [sameRows]
  exact h

theorem chunk0_eq (w : ℕ) : scoreChunk w 0 = scoreOne w 0 + scoreOne w 1 + scoreOne w 2 := by
  let B := matrix 7 w
  have hs : chunk B 0 = ((cachedGroups B).drop 0).take 1 ++ ((cachedGroups B).drop 1).take 1 ++ ((cachedGroups B).drop 2).take 1 := rfl
  change evaluateWithCache B (chunk B 0) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk1_eq (w : ℕ) : scoreChunk w 1 = scoreOne w 3 + scoreOne w 4 + scoreOne w 5 := by
  let B := matrix 7 w
  have hs : chunk B 1 = ((cachedGroups B).drop 3).take 1 ++ ((cachedGroups B).drop 4).take 1 ++ ((cachedGroups B).drop 5).take 1 := rfl
  change evaluateWithCache B (chunk B 1) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk2_eq (w : ℕ) : scoreChunk w 2 = scoreOne w 6 + scoreOne w 7 + scoreOne w 8 := by
  let B := matrix 7 w
  have hs : chunk B 2 = ((cachedGroups B).drop 6).take 1 ++ ((cachedGroups B).drop 7).take 1 ++ ((cachedGroups B).drop 8).take 1 := rfl
  change evaluateWithCache B (chunk B 2) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk3_eq (w : ℕ) : scoreChunk w 3 = scoreOne w 9 + scoreOne w 10 + scoreOne w 11 := by
  let B := matrix 7 w
  have hs : chunk B 3 = ((cachedGroups B).drop 9).take 1 ++ ((cachedGroups B).drop 10).take 1 ++ ((cachedGroups B).drop 11).take 1 := rfl
  change evaluateWithCache B (chunk B 3) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk4_eq (w : ℕ) : scoreChunk w 4 = scoreOne w 12 + scoreOne w 13 + scoreOne w 14 := by
  let B := matrix 7 w
  have hs : chunk B 4 = ((cachedGroups B).drop 12).take 1 ++ ((cachedGroups B).drop 13).take 1 ++ ((cachedGroups B).drop 14).take 1 := rfl
  change evaluateWithCache B (chunk B 4) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk5_eq (w : ℕ) : scoreChunk w 5 = scoreOne w 15 + scoreOne w 16 + scoreOne w 17 := by
  let B := matrix 7 w
  have hs : chunk B 5 = ((cachedGroups B).drop 15).take 1 ++ ((cachedGroups B).drop 16).take 1 ++ ((cachedGroups B).drop 17).take 1 := rfl
  change evaluateWithCache B (chunk B 5) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

theorem chunk6_eq (w : ℕ) : scoreChunk w 6 = scoreOne w 18 + scoreOne w 19 := by
  let B := matrix 7 w
  have hs : chunk B 6 = ((cachedGroups B).drop 18).take 1 ++ ((cachedGroups B).drop 19).take 1 := rfl
  change evaluateWithCache B (chunk B 6) = _
  rw [hs]
  simp only [scoreOne, evaluateWithCache, List.map_append, List.sum_append, B]

end Erdos23Certificate104To104VectorCounted
