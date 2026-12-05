import Erdos23Certificate105To105FusedParts

namespace Erdos23Certificate105To105Indexed
open Erdos23Enumeration Erdos23Certificate105To105Fused Erdos23Certificate105To105PreparedCounted
set_option maxRecDepth 12000

def indexedGram : EvaluatedRootGroup 25 7 105 105 where
  group := compactGram.group
  evaluate B _ := (Nat.descFactorial 0 0 : ℤ) *
    aggregateMomentTwoRootsIndexed 25 B (compactRootLists B 3 (matrix 3 0x3))
      coefficient 14 (fun (a,b) => a * 128 + b)
  correct B roots := by
    change (Nat.descFactorial 0 0 : ℤ) *
      aggregateMomentTwoRootsIndexed 25 B (compactRootLists B 3 (matrix 3 0x3))
        coefficient 14 (fun (a,b) => a * 128 + b) = _
    rw [aggregateMomentTwoRootsIndexed_eq]
    exact compactGram.correct B roots

def indexed : EvaluatedRootGroup 25 7 105 105 := upper.append indexedGram rfl rfl

def indexedCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 105 105) :=
  [⟨group0, compactRootSource B 3 0x1⟩, ⟨indexed, compactRootSource B 3 0x3⟩, ⟨group2, compactRootSource B 4 0x1e⟩, ⟨group3, compactRootSource B 5 0x0⟩, ⟨group4, compactRootSource B 5 0x1⟩, ⟨group5, compactRootSource B 5 0x3⟩, ⟨group6, compactRootSource B 5 0xc⟩, ⟨group7, compactRootSource B 5 0xb⟩, ⟨group8, compactRootSource B 5 0x4c⟩, ⟨group9, compactRootSource B 5 0x1e⟩, ⟨group10, compactRootSource B 5 0x4d⟩, ⟨group11, compactRootSource B 5 0x56⟩, ⟨group12, compactRootSource B 5 0xec⟩, ⟨group13, compactRootSource B 5 0xde⟩, ⟨group14, compactRootSource B 5 0xd⟩, ⟨group15, compactRootSource B 5 0x5e⟩, ⟨group16, compactRootSource B 4 0xc⟩]

def indexedScore (word : ℕ) : ℤ := evaluateWithCache (matrix 7 word) (indexedCache (matrix 7 word))

set_option maxHeartbeats 0 in
private theorem indexedGroupData (B : AdjMatrix 7) :
    ((indexedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 105 105)) =
      ((fusedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 105 105)) :=
  rfl

theorem indexedScore_eq (word : ℕ) : indexedScore word = Erdos23Certificate105To105PreparedCounted.computedScore word := by
  rw [← fusedScore_eq]
  simp only [indexedScore, fusedScore, evaluateWithCache_eq, indexedGroupData]

def scoreIndexedChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop (3 * i)).take 3)

def scoreIndexedOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop i).take 1)

theorem scoreIndexedChunk_eq (word i : ℕ) : scoreIndexedChunk word i = scoreChunk word i := by
  rw [← scoreFusedChunk_eq]
  simp only [scoreIndexedChunk, scoreFusedChunk, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

theorem scoreIndexedOne_eq (word i : ℕ) : scoreIndexedOne word i = scoreOne word i := by
  rw [← scoreFusedOne_eq]
  simp only [scoreIndexedOne, scoreFusedOne, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

end Erdos23Certificate105To105Indexed
