import Erdos23Certificate87To88Pruned
import DeletionWordReplay

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def largeGroups : List (RootedRowGroup 25 8 87 88) :=
  [group7.group, group8.group, group9.group, group10.group, group11.group, group12.group, group13.group, group14.group, group15.group, group16.group, group17.group, group18.group, group19.group, group20.group, group21.group, group22.group, group23.group, group24.group, group25.group, group26.group, group27.group, group28.group, group29.group, group30.group, group31.group, group32.group, group33.group, group34.group, group35.group, group36.group, group37.group, group38.group, group39.group, group40.group, group41.group, group42.group, group43.group, group44.group]

def largeRows : List (ℕ × GraphRow 25 8 87 88) :=
  (largeGroups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)

def largeCache (B : AdjMatrix 8) : List (EvaluatedRootCache B 25 87 88) := [
  ⟨group7, degreePrunedRootSource B 6 0x0⟩,
  ⟨group8, degreePrunedRootSource B 6 0x1⟩,
  ⟨group9, degreePrunedRootSource B 6 0x3⟩,
  ⟨group10, degreePrunedRootSource B 6 0xb⟩,
  ⟨group11, degreePrunedRootSource B 6 0xc⟩,
  ⟨group12, degreePrunedRootSource B 6 0xd⟩,
  ⟨group13, degreePrunedRootSource B 6 0x1e⟩,
  ⟨group14, degreePrunedRootSource B 6 0x4b⟩,
  ⟨group15, degreePrunedRootSource B 6 0x4c⟩,
  ⟨group16, degreePrunedRootSource B 6 0x4d⟩,
  ⟨group17, degreePrunedRootSource B 6 0x56⟩,
  ⟨group18, degreePrunedRootSource B 6 0x5e⟩,
  ⟨group19, degreePrunedRootSource B 6 0xde⟩,
  ⟨group20, degreePrunedRootSource B 6 0xec⟩,
  ⟨group21, degreePrunedRootSource B 6 0x44b⟩,
  ⟨group22, degreePrunedRootSource B 6 0x44c⟩,
  ⟨group23, degreePrunedRootSource B 6 0x44d⟩,
  ⟨group24, degreePrunedRootSource B 6 0x454⟩,
  ⟨group25, degreePrunedRootSource B 6 0x455⟩,
  ⟨group26, degreePrunedRootSource B 6 0x456⟩,
  ⟨group27, degreePrunedRootSource B 6 0x45e⟩,
  ⟨group28, degreePrunedRootSource B 6 0x49e⟩,
  ⟨group29, degreePrunedRootSource B 6 0x4a0⟩,
  ⟨group30, degreePrunedRootSource B 6 0x4a1⟩,
  ⟨group31, degreePrunedRootSource B 6 0x4a3⟩,
  ⟨group32, degreePrunedRootSource B 6 0x4ac⟩,
  ⟨group33, degreePrunedRootSource B 6 0x4ad⟩,
  ⟨group34, degreePrunedRootSource B 6 0x4de⟩,
  ⟨group35, degreePrunedRootSource B 6 0x4ec⟩,
  ⟨group36, degreePrunedRootSource B 6 0xcde⟩,
  ⟨group37, degreePrunedRootSource B 6 0xce0⟩,
  ⟨group38, degreePrunedRootSource B 6 0xce2⟩,
  ⟨group39, degreePrunedRootSource B 6 0xce6⟩,
  ⟨group40, degreePrunedRootSource B 6 0xcec⟩,
  ⟨group41, degreePrunedRootSource B 6 0xd70⟩,
  ⟨group42, degreePrunedRootSource B 6 0xd78⟩,
  ⟨group43, degreePrunedRootSource B 6 0xdf8⟩,
  ⟨group44, degreePrunedRootSource B 6 0x1df8⟩,
]

def largeScore (word : ℕ) : ℤ :=
  evaluateWithCache (matrix 8 word) (largeCache (matrix 8 word))

theorem largeScore_eq (word : ℕ) : largeScore word =
    certifiedScore largeRows (matrix 8 word) := by
  unfold largeScore largeRows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl


end Erdos23Certificate87To88
