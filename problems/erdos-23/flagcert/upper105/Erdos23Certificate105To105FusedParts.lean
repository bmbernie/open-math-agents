import Erdos23Certificate105To105Fused
import Erdos23Certificate105To105PreparedCountedParts

/-! Reuse the same score partition with the combined path Gram rows. -/

namespace Erdos23Certificate105To105Fused

open Erdos23Enumeration
open Erdos23Certificate105To105PreparedCounted

def scoreFusedChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((fusedCache B).drop (3 * i)).take 3)

def scoreFusedOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((fusedCache B).drop i).take 1)

set_option maxHeartbeats 0 in
private theorem fusedGroupData (B : AdjMatrix 7) :
    ((fusedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 105 105)) =
      ((cachedGroups B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 105 105)) :=
  rfl

theorem scoreFusedChunk_eq (word i : ℕ) : scoreFusedChunk word i = scoreChunk word i := by
  simp only [scoreFusedChunk, scoreChunk, chunk, evaluateWithCache_eq,
    List.map_take, List.map_drop, fusedGroupData]

theorem scoreFusedOne_eq (word i : ℕ) : scoreFusedOne word i = scoreOne word i := by
  simp only [scoreFusedOne, scoreOne, evaluateWithCache_eq,
    List.map_take, List.map_drop, fusedGroupData]

end Erdos23Certificate105To105Fused
