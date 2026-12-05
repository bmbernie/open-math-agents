import Erdos23Certificate89H8SimpleGroups
import Erdos23Certificate89H8Group1
import Erdos23Certificate89H8Group4
import Erdos23Certificate89H8Group15
import Erdos23Certificate89H8Group21
import Erdos23Certificate89H8Group29
import Erdos23Certificate89H8Group30
import Erdos23Certificate89H8Group31
import Erdos23Certificate89H8Group37
import Erdos23Certificate89H8Group43
import Erdos23Certificate89H8Group48
import Erdos23Certificate89H8Group49
import Erdos23Certificate89H8Group51
import FlagHosts8
import DegreePrunedRootReplay

namespace Erdos23Certificate89H8
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def cachedGroups (B : AdjMatrix 8) : List (EvaluatedRootCache B 25 89 89) :=
  [⟨Erdos23Certificate89H8Group0.group, degreePrunedRootSource B 0 0x0⟩,
   ⟨Erdos23Certificate89H8Group1.group, degreePrunedRootSource B 4 0xc⟩,
   ⟨Erdos23Certificate89H8Group2.group, degreePrunedRootSource B 6 0x0⟩,
   ⟨Erdos23Certificate89H8Group3.group, degreePrunedRootSource B 6 0x4a0⟩,
   ⟨Erdos23Certificate89H8Group4.group, degreePrunedRootSource B 4 0x0⟩,
   ⟨Erdos23Certificate89H8Group5.group, degreePrunedRootSource B 6 0xce0⟩,
   ⟨Erdos23Certificate89H8Group6.group, degreePrunedRootSource B 6 0xdf8⟩,
   ⟨Erdos23Certificate89H8Group7.group, degreePrunedRootSource B 5 0xb⟩,
   ⟨Erdos23Certificate89H8Group8.group, degreePrunedRootSource B 5 0xde⟩,
   ⟨Erdos23Certificate89H8Group9.group, degreePrunedRootSource B 6 0xde⟩,
   ⟨Erdos23Certificate89H8Group10.group, degreePrunedRootSource B 6 0xcec⟩,
   ⟨Erdos23Certificate89H8Group11.group, degreePrunedRootSource B 6 0xc⟩,
   ⟨Erdos23Certificate89H8Group12.group, degreePrunedRootSource B 6 0xd78⟩,
   ⟨Erdos23Certificate89H8Group13.group, degreePrunedRootSource B 6 0x3⟩,
   ⟨Erdos23Certificate89H8Group14.group, degreePrunedRootSource B 6 0xd70⟩,
   ⟨Erdos23Certificate89H8Group15.group, degreePrunedRootSource B 4 0x1e⟩,
   ⟨Erdos23Certificate89H8Group16.group, degreePrunedRootSource B 6 0xd⟩,
   ⟨Erdos23Certificate89H8Group17.group, degreePrunedRootSource B 6 0x56⟩,
   ⟨Erdos23Certificate89H8Group18.group, degreePrunedRootSource B 6 0x455⟩,
   ⟨Erdos23Certificate89H8Group19.group, degreePrunedRootSource B 6 0xec⟩,
   ⟨Erdos23Certificate89H8Group20.group, degreePrunedRootSource B 6 0x4ad⟩,
   ⟨Erdos23Certificate89H8Group21.group, degreePrunedRootSource B 4 0xd⟩,
   ⟨Erdos23Certificate89H8Group22.group, degreePrunedRootSource B 6 0xce2⟩,
   ⟨Erdos23Certificate89H8Group23.group, degreePrunedRootSource B 6 0x1⟩,
   ⟨Erdos23Certificate89H8Group24.group, degreePrunedRootSource B 6 0xb⟩,
   ⟨Erdos23Certificate89H8Group25.group, degreePrunedRootSource B 6 0x454⟩,
   ⟨Erdos23Certificate89H8Group26.group, degreePrunedRootSource B 6 0x4de⟩,
   ⟨Erdos23Certificate89H8Group27.group, degreePrunedRootSource B 6 0x4ac⟩,
   ⟨Erdos23Certificate89H8Group28.group, degreePrunedRootSource B 6 0xce6⟩,
   ⟨Erdos23Certificate89H8Group29.group, degreePrunedRootSource B 3 0x3⟩,
   ⟨Erdos23Certificate89H8Group30.group, degreePrunedRootSource B 4 0x1⟩,
   ⟨Erdos23Certificate89H8Group31.group, degreePrunedRootSource B 4 0xb⟩,
   ⟨Erdos23Certificate89H8Group32.group, degreePrunedRootSource B 6 0x4c⟩,
   ⟨Erdos23Certificate89H8Group33.group, degreePrunedRootSource B 6 0x44c⟩,
   ⟨Erdos23Certificate89H8Group34.group, degreePrunedRootSource B 6 0x1e⟩,
   ⟨Erdos23Certificate89H8Group35.group, degreePrunedRootSource B 6 0x4a1⟩,
   ⟨Erdos23Certificate89H8Group36.group, degreePrunedRootSource B 6 0x49e⟩,
   ⟨Erdos23Certificate89H8Group37.group, degreePrunedRootSource B 3 0x1⟩,
   ⟨Erdos23Certificate89H8Group38.group, degreePrunedRootSource B 6 0x1df8⟩,
   ⟨Erdos23Certificate89H8Group39.group, degreePrunedRootSource B 6 0x4ec⟩,
   ⟨Erdos23Certificate89H8Group40.group, degreePrunedRootSource B 6 0x4b⟩,
   ⟨Erdos23Certificate89H8Group41.group, degreePrunedRootSource B 6 0x456⟩,
   ⟨Erdos23Certificate89H8Group42.group, degreePrunedRootSource B 6 0x4a3⟩,
   ⟨Erdos23Certificate89H8Group43.group, degreePrunedRootSource B 4 0x3⟩,
   ⟨Erdos23Certificate89H8Group44.group, degreePrunedRootSource B 6 0x5e⟩,
   ⟨Erdos23Certificate89H8Group45.group, degreePrunedRootSource B 6 0x4d⟩,
   ⟨Erdos23Certificate89H8Group46.group, degreePrunedRootSource B 6 0x44d⟩,
   ⟨Erdos23Certificate89H8Group47.group, degreePrunedRootSource B 6 0xcde⟩,
   ⟨Erdos23Certificate89H8Group48.group, degreePrunedRootSource B 3 0x0⟩,
   ⟨Erdos23Certificate89H8Group49.group, degreePrunedRootSource B 2 0x0⟩,
   ⟨Erdos23Certificate89H8Group50.group, degreePrunedRootSource B 6 0x45e⟩,
   ⟨Erdos23Certificate89H8Group51.group, degreePrunedRootSource B 2 0x1⟩,
   ⟨Erdos23Certificate89H8Group52.group, degreePrunedRootSource B 5 0xd⟩,
   ⟨Erdos23Certificate89H8Group53.group, degreePrunedRootSource B 3 0x0⟩,
   ⟨Erdos23Certificate89H8Group54.group, degreePrunedRootSource B 5 0xc⟩,
   ⟨Erdos23Certificate89H8Group55.group, degreePrunedRootSource B 4 0x3⟩,
   ⟨Erdos23Certificate89H8Group56.group, degreePrunedRootSource B 6 0x44b⟩,
   ⟨Erdos23Certificate89H8Group57.group, degreePrunedRootSource B 5 0x3⟩,
   ⟨Erdos23Certificate89H8Group58.group, degreePrunedRootSource B 5 0xec⟩,
   ⟨Erdos23Certificate89H8Group59.group, degreePrunedRootSource B 5 0x0⟩]

def groups : List (RootedRowGroup 25 8 89 89) :=
  [Erdos23Certificate89H8Group0.group.group, Erdos23Certificate89H8Group1.group.group, Erdos23Certificate89H8Group2.group.group, Erdos23Certificate89H8Group3.group.group, Erdos23Certificate89H8Group4.group.group, Erdos23Certificate89H8Group5.group.group, Erdos23Certificate89H8Group6.group.group, Erdos23Certificate89H8Group7.group.group, Erdos23Certificate89H8Group8.group.group, Erdos23Certificate89H8Group9.group.group, Erdos23Certificate89H8Group10.group.group, Erdos23Certificate89H8Group11.group.group, Erdos23Certificate89H8Group12.group.group, Erdos23Certificate89H8Group13.group.group, Erdos23Certificate89H8Group14.group.group, Erdos23Certificate89H8Group15.group.group, Erdos23Certificate89H8Group16.group.group, Erdos23Certificate89H8Group17.group.group, Erdos23Certificate89H8Group18.group.group, Erdos23Certificate89H8Group19.group.group, Erdos23Certificate89H8Group20.group.group, Erdos23Certificate89H8Group21.group.group, Erdos23Certificate89H8Group22.group.group, Erdos23Certificate89H8Group23.group.group, Erdos23Certificate89H8Group24.group.group, Erdos23Certificate89H8Group25.group.group, Erdos23Certificate89H8Group26.group.group, Erdos23Certificate89H8Group27.group.group, Erdos23Certificate89H8Group28.group.group, Erdos23Certificate89H8Group29.group.group, Erdos23Certificate89H8Group30.group.group, Erdos23Certificate89H8Group31.group.group, Erdos23Certificate89H8Group32.group.group, Erdos23Certificate89H8Group33.group.group, Erdos23Certificate89H8Group34.group.group, Erdos23Certificate89H8Group35.group.group, Erdos23Certificate89H8Group36.group.group, Erdos23Certificate89H8Group37.group.group, Erdos23Certificate89H8Group38.group.group, Erdos23Certificate89H8Group39.group.group, Erdos23Certificate89H8Group40.group.group, Erdos23Certificate89H8Group41.group.group, Erdos23Certificate89H8Group42.group.group, Erdos23Certificate89H8Group43.group.group, Erdos23Certificate89H8Group44.group.group, Erdos23Certificate89H8Group45.group.group, Erdos23Certificate89H8Group46.group.group, Erdos23Certificate89H8Group47.group.group, Erdos23Certificate89H8Group48.group.group, Erdos23Certificate89H8Group49.group.group, Erdos23Certificate89H8Group50.group.group, Erdos23Certificate89H8Group51.group.group, Erdos23Certificate89H8Group52.group.group, Erdos23Certificate89H8Group53.group.group, Erdos23Certificate89H8Group54.group.group, Erdos23Certificate89H8Group55.group.group, Erdos23Certificate89H8Group56.group.group, Erdos23Certificate89H8Group57.group.group, Erdos23Certificate89H8Group58.group.group, Erdos23Certificate89H8Group59.group.group]

def graphRows := (groups.flatMap RootedRowGroup.plainRows).map fun (weight,row) => (weight,row.graphRow)

def score (B : AdjMatrix 8) : ℤ := evaluateWithCache B (cachedGroups B)

theorem score_eq (B : AdjMatrix 8) : score B = certifiedScore graphRows B := by
  unfold score graphRows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate89H8
