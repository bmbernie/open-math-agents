import Erdos23Certificate104To104VectorCountedParts
import Erdos23Certificate104To104IndexedGroup16
import Erdos23Certificate104To104IndexedGroup17
import Erdos23Certificate104To104IndexedGroup18

namespace Erdos23Certificate104To104Indexed
open Erdos23Enumeration Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def indexedCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 104 104) :=
  [⟨group0, compactRootSource B 4 0x1⟩, ⟨group1, compactRootSource B 4 0x3⟩, ⟨group2, compactRootSource B 4 0xd⟩, ⟨group3, compactRootSource B 5 0x0⟩, ⟨group4, compactRootSource B 5 0x1⟩, ⟨group5, compactRootSource B 5 0x3⟩, ⟨group6, compactRootSource B 5 0xb⟩, ⟨group7, compactRootSource B 5 0x4c⟩, ⟨group8, compactRootSource B 5 0x1e⟩, ⟨group9, compactRootSource B 5 0x4b⟩, ⟨group10, compactRootSource B 5 0x4d⟩, ⟨group11, compactRootSource B 5 0x56⟩, ⟨group12, compactRootSource B 5 0xec⟩, ⟨group13, compactRootSource B 5 0xde⟩, ⟨group14, compactRootSource B 5 0xc⟩, ⟨group15, compactRootSource B 5 0xd⟩, ⟨Erdos23Certificate104To104IndexedGroup16.group, compactRootSource B 3 0x1⟩, ⟨Erdos23Certificate104To104IndexedGroup17.group, compactRootSource B 3 0x0⟩, ⟨Erdos23Certificate104To104IndexedGroup18.group, compactRootSource B 3 0x3⟩, ⟨group19, compactRootSource B 5 0x5e⟩]

private theorem indexedGroupData (B : AdjMatrix 7) :
    ((indexedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 104 104)) =
      ((cachedGroups B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 104 104)) :=
  rfl

def indexedScore (word : ℕ) : ℤ := evaluateWithCache (matrix 7 word) (indexedCache (matrix 7 word))

theorem indexedScore_eq (word : ℕ) : indexedScore word = Erdos23Certificate104To104VectorCounted.computedScore word := by
  simp only [indexedScore, computedScore, evaluateWithCache_eq, indexedGroupData]

def scoreIndexedChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop (3 * i)).take 3)

def scoreIndexedOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop i).take 1)

theorem scoreIndexedChunk_eq (word i : ℕ) : scoreIndexedChunk word i = scoreChunk word i := by
  simp only [scoreIndexedChunk, scoreChunk, chunk, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

theorem scoreIndexedOne_eq (word i : ℕ) : scoreIndexedOne word i = scoreOne word i := by
  simp only [scoreIndexedOne, scoreOne, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

end Erdos23Certificate104To104Indexed
