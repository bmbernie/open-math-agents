import Erdos23Certificate85To86Optimized
import CompactRootReplay

namespace Erdos23Certificate85To86Optimized
open Erdos23Enumeration

def compactCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 85 86) :=
  [⟨group0, compactRootSource B 5 0⟩, ⟨group1, compactRootSource B 5 12⟩, ⟨group2, compactRootSource B 5 11⟩, ⟨group3, compactRootSource B 5 13⟩, ⟨group4, compactRootSource B 5 75⟩, ⟨group5, compactRootSource B 5 86⟩, ⟨group6, compactRootSource B 5 94⟩, ⟨group7, compactRootSource B 5 222⟩, ⟨group8, compactRootSource B 0 0⟩, ⟨group9, compactRootSource B 2 1⟩, ⟨group10, compactRootSource B 5 1⟩, ⟨group11, compactRootSource B 5 77⟩, ⟨group12, compactRootSource B 5 236⟩, ⟨group13, compactRootSource B 2 0⟩, ⟨group14, compactRootSource B 3 1⟩, ⟨group15, compactRootSource B 5 3⟩, ⟨group16, compactRootSource B 5 30⟩, ⟨group17, compactRootSource B 3 3⟩, ⟨group18, compactRootSource B 3 0⟩, ⟨group19, compactRootSource B 5 13⟩, ⟨group20, compactRootSource B 5 30⟩, ⟨group21, compactRootSource B 5 94⟩, ⟨group22, compactRootSource B 5 236⟩, ⟨group23, compactRootSource B 5 222⟩, ⟨group24, compactRootSource B 5 76⟩, ⟨group25, compactRootSource B 5 86⟩, ⟨group26, compactRootSource B 5 76⟩]

def compactScore (word : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (compactCache B)

theorem compactScore_eq (word : ℕ) : compactScore word =
    certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow))
      (matrix 7 word) := by
  unfold compactScore
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate85To86Optimized
