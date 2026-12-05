import Erdos23Certificate101To102H8Group0
import Erdos23Certificate101To102H8Group1
import Erdos23Certificate101To102H8Group2
import Erdos23Certificate101To102H8Group3
import Erdos23Certificate101To102H8Group4
import Erdos23Certificate101To102H8Group5
import Erdos23Certificate101To102H8Group6
import Erdos23Certificate101To102H8Group7
import Erdos23Certificate101To102H8Group8
import Erdos23Certificate101To102H8Group9
import Erdos23Certificate101To102H8Group10
import Erdos23Certificate101To102H8Group11
import Erdos23Certificate101To102H8Group12
import Erdos23Certificate101To102H8Group13
import Erdos23Certificate101To102H8Group14
import Erdos23Certificate101To102H8Group15
import Erdos23Certificate101To102H8Group16
import Erdos23Certificate101To102H8Group17
import Erdos23Certificate101To102H8Group18
import Erdos23Certificate101To102H8Group19
import Erdos23Certificate101To102H8Group20
import Erdos23Certificate101To102H8Group21
import Erdos23Certificate101To102H8Group22
import Erdos23Certificate101To102H8Group23
import Erdos23Certificate101To102H8Group24
import Erdos23Certificate101To102H8Group25
import Erdos23Certificate101To102H8Group26
import Erdos23Certificate101To102H8Group27
import Erdos23Certificate101To102H8Group28
import Erdos23Certificate101To102H8Group29
import Erdos23Certificate101To102H8Group30
import Erdos23Certificate101To102H8Group31
import Erdos23Certificate101To102H8Group32
import Erdos23Certificate101To102H8Group33
import Erdos23Certificate101To102H8Group34
import Erdos23Certificate101To102H8Group35
import Erdos23Certificate101To102H8Group36
import Erdos23Certificate101To102H8Group37
import Erdos23Certificate101To102H8Group38
import Erdos23Certificate101To102H8Group39
import Erdos23Certificate101To102H8Group40
import Erdos23Certificate101To102H8Group41
import Erdos23Certificate101To102H8Group42
import FlagHosts8
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def cachedGroups (B : AdjMatrix 8) : List (EvaluatedRootCache B 25 101 102) :=
  [⟨Erdos23Certificate101To102H8Group0.group, degreePrunedRootSource B 5 0xc⟩,
   ⟨Erdos23Certificate101To102H8Group1.group, degreePrunedRootSource B 6 0x0⟩,
   ⟨Erdos23Certificate101To102H8Group2.group, degreePrunedRootSource B 6 0x1⟩,
   ⟨Erdos23Certificate101To102H8Group3.group, degreePrunedRootSource B 6 0xc⟩,
   ⟨Erdos23Certificate101To102H8Group4.group, degreePrunedRootSource B 6 0x4c⟩,
   ⟨Erdos23Certificate101To102H8Group5.group, degreePrunedRootSource B 6 0xd⟩,
   ⟨Erdos23Certificate101To102H8Group6.group, degreePrunedRootSource B 6 0x4d⟩,
   ⟨Erdos23Certificate101To102H8Group7.group, degreePrunedRootSource B 6 0x56⟩,
   ⟨Erdos23Certificate101To102H8Group8.group, degreePrunedRootSource B 6 0x454⟩,
   ⟨Erdos23Certificate101To102H8Group9.group, degreePrunedRootSource B 6 0x4a0⟩,
   ⟨Erdos23Certificate101To102H8Group10.group, degreePrunedRootSource B 6 0x4a1⟩,
   ⟨Erdos23Certificate101To102H8Group11.group, degreePrunedRootSource B 6 0x4ac⟩,
   ⟨Erdos23Certificate101To102H8Group12.group, degreePrunedRootSource B 6 0xec⟩,
   ⟨Erdos23Certificate101To102H8Group13.group, degreePrunedRootSource B 6 0x4ad⟩,
   ⟨Erdos23Certificate101To102H8Group14.group, degreePrunedRootSource B 6 0xce0⟩,
   ⟨Erdos23Certificate101To102H8Group15.group, degreePrunedRootSource B 6 0x1df8⟩,
   ⟨Erdos23Certificate101To102H8Group16.group, degreePrunedRootSource B 6 0x44b⟩,
   ⟨Erdos23Certificate101To102H8Group17.group, degreePrunedRootSource B 6 0x4a3⟩,
   ⟨Erdos23Certificate101To102H8Group18.group, degreePrunedRootSource B 3 0x0⟩,
   ⟨Erdos23Certificate101To102H8Group19.group, degreePrunedRootSource B 4 0xb⟩,
   ⟨Erdos23Certificate101To102H8Group20.group, degreePrunedRootSource B 4 0xc⟩,
   ⟨Erdos23Certificate101To102H8Group21.group, degreePrunedRootSource B 6 0x455⟩,
   ⟨Erdos23Certificate101To102H8Group22.group, degreePrunedRootSource B 6 0xd78⟩,
   ⟨Erdos23Certificate101To102H8Group23.group, degreePrunedRootSource B 2 0x1⟩,
   ⟨Erdos23Certificate101To102H8Group24.group, degreePrunedRootSource B 6 0xd70⟩,
   ⟨Erdos23Certificate101To102H8Group25.group, degreePrunedRootSource B 4 0x3⟩,
   ⟨Erdos23Certificate101To102H8Group26.group, degreePrunedRootSource B 6 0x3⟩,
   ⟨Erdos23Certificate101To102H8Group27.group, degreePrunedRootSource B 6 0x44d⟩,
   ⟨Erdos23Certificate101To102H8Group28.group, degreePrunedRootSource B 6 0x5e⟩,
   ⟨Erdos23Certificate101To102H8Group29.group, degreePrunedRootSource B 6 0xde⟩,
   ⟨Erdos23Certificate101To102H8Group30.group, degreePrunedRootSource B 6 0xce6⟩,
   ⟨Erdos23Certificate101To102H8Group31.group, degreePrunedRootSource B 6 0x44c⟩,
   ⟨Erdos23Certificate101To102H8Group32.group, degreePrunedRootSource B 1 0x0⟩,
   ⟨Erdos23Certificate101To102H8Group33.group, degreePrunedRootSource B 4 0x1⟩,
   ⟨Erdos23Certificate101To102H8Group34.group, degreePrunedRootSource B 3 0x1⟩,
   ⟨Erdos23Certificate101To102H8Group35.group, degreePrunedRootSource B 3 0x3⟩,
   ⟨Erdos23Certificate101To102H8Group36.group, degreePrunedRootSource B 4 0xd⟩,
   ⟨Erdos23Certificate101To102H8Group37.group, degreePrunedRootSource B 6 0xce2⟩,
   ⟨Erdos23Certificate101To102H8Group38.group, degreePrunedRootSource B 6 0x456⟩,
   ⟨Erdos23Certificate101To102H8Group39.group, degreePrunedRootSource B 6 0xb⟩,
   ⟨Erdos23Certificate101To102H8Group40.group, degreePrunedRootSource B 4 0x0⟩,
   ⟨Erdos23Certificate101To102H8Group41.group, degreePrunedRootSource B 4 0x1e⟩,
   ⟨Erdos23Certificate101To102H8Group42.group, degreePrunedRootSource B 6 0x49e⟩]

def groups : List (RootedRowGroup 25 8 101 102) :=
  [Erdos23Certificate101To102H8Group0.group.group, Erdos23Certificate101To102H8Group1.group.group, Erdos23Certificate101To102H8Group2.group.group, Erdos23Certificate101To102H8Group3.group.group, Erdos23Certificate101To102H8Group4.group.group, Erdos23Certificate101To102H8Group5.group.group, Erdos23Certificate101To102H8Group6.group.group, Erdos23Certificate101To102H8Group7.group.group, Erdos23Certificate101To102H8Group8.group.group, Erdos23Certificate101To102H8Group9.group.group, Erdos23Certificate101To102H8Group10.group.group, Erdos23Certificate101To102H8Group11.group.group, Erdos23Certificate101To102H8Group12.group.group, Erdos23Certificate101To102H8Group13.group.group, Erdos23Certificate101To102H8Group14.group.group, Erdos23Certificate101To102H8Group15.group.group, Erdos23Certificate101To102H8Group16.group.group, Erdos23Certificate101To102H8Group17.group.group, Erdos23Certificate101To102H8Group18.group.group, Erdos23Certificate101To102H8Group19.group.group, Erdos23Certificate101To102H8Group20.group.group, Erdos23Certificate101To102H8Group21.group.group, Erdos23Certificate101To102H8Group22.group.group, Erdos23Certificate101To102H8Group23.group.group, Erdos23Certificate101To102H8Group24.group.group, Erdos23Certificate101To102H8Group25.group.group, Erdos23Certificate101To102H8Group26.group.group, Erdos23Certificate101To102H8Group27.group.group, Erdos23Certificate101To102H8Group28.group.group, Erdos23Certificate101To102H8Group29.group.group, Erdos23Certificate101To102H8Group30.group.group, Erdos23Certificate101To102H8Group31.group.group, Erdos23Certificate101To102H8Group32.group.group, Erdos23Certificate101To102H8Group33.group.group, Erdos23Certificate101To102H8Group34.group.group, Erdos23Certificate101To102H8Group35.group.group, Erdos23Certificate101To102H8Group36.group.group, Erdos23Certificate101To102H8Group37.group.group, Erdos23Certificate101To102H8Group38.group.group, Erdos23Certificate101To102H8Group39.group.group, Erdos23Certificate101To102H8Group40.group.group, Erdos23Certificate101To102H8Group41.group.group, Erdos23Certificate101To102H8Group42.group.group]

def graphRows := (groups.flatMap RootedRowGroup.plainRows).map fun (weight,row) => (weight,row.graphRow)

def score (B : AdjMatrix 8) : ℤ := evaluateWithCache B (cachedGroups B)

theorem score_eq (B : AdjMatrix 8) : score B = certifiedScore graphRows B := by
  unfold score graphRows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate101To102H8
