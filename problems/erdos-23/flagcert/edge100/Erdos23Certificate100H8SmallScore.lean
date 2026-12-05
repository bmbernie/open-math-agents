import Erdos23Certificate100H8SmallGroup0
import Erdos23Certificate100H8SmallGroup1
import Erdos23Certificate100H8SmallGroup2
import Erdos23Certificate100H8SmallGroup3
import Erdos23Certificate100H8SmallGroup4
import Erdos23Certificate100H8SmallGroup5
import Erdos23Certificate100H8SmallGroup6
import Erdos23Certificate100H8SmallGroup7
import Erdos23Certificate100H8SmallGroup8
import Erdos23Certificate100H8SmallGroup9
import Erdos23Certificate100H8SmallGroup10
import Erdos23Certificate100H8SmallGroup11
import Erdos23Certificate100H8SmallGroup12
import Erdos23Certificate100H8SmallGroup13
import Erdos23Certificate100H8SmallGroup14
import Erdos23Certificate100H8SmallGroup15
import Erdos23Certificate100H8SmallGroup16
import Erdos23Certificate100H8SmallGroup17
import Erdos23Certificate100H8SmallGroup18
import Erdos23Certificate100H8SmallGroup19
import Erdos23Certificate100H8SmallGroup20
import Erdos23Certificate100H8SmallGroup21
import Erdos23Certificate100H8SmallGroup22
import Erdos23Certificate100H8SmallGroup23
import Erdos23Certificate100H8SmallGroup24
import Erdos23Certificate100H8SmallGroup25
import Erdos23Certificate100H8SmallGroup26
import Erdos23Certificate100H8SmallGroup27
import Erdos23Certificate100H8SmallGroup28
import Erdos23Certificate100H8SmallGroup29
import Erdos23Certificate100H8SmallGroup30
import Erdos23Certificate100H8SmallGroup31
import Erdos23Certificate100H8SmallGroup32
import Erdos23Certificate100H8SmallGroup33
import Erdos23Certificate100H8SmallGroup34
import Erdos23Certificate100H8SmallGroup35
import Erdos23Certificate100H8SmallGroup36
import Erdos23Certificate100H8SmallGroup37
import Erdos23Certificate100H8SmallGroup38
import Erdos23Certificate100H8SmallGroup39
import Erdos23Certificate100H8SmallGroup40
import Erdos23Certificate100H8SmallGroup41
import Erdos23Certificate100H8SmallGroup42
import Erdos23Certificate100H8SmallGroup43
import Erdos23Certificate100H8SmallGroup44
import Erdos23Certificate100H8SmallGroup45
import Erdos23Certificate100H8SmallGroup46
import Erdos23Certificate100H8SmallGroup47
import Erdos23Certificate100H8SmallGroup48
import Erdos23Certificate100H8SmallGroup49
import Erdos23Certificate100H8SmallGroup50
import Erdos23Certificate100H8SmallGroup51
import Erdos23Certificate100H8SmallGroup52
import FlagHosts8
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8Small
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def cachedGroups (B : AdjMatrix 8) : List (EvaluatedRootCache B 25 100 100) :=
  [⟨Erdos23Certificate100H8SmallGroup0.group, degreePrunedRootSource B 1 0x0⟩,
   ⟨Erdos23Certificate100H8SmallGroup1.group, degreePrunedRootSource B 3 0x0⟩,
   ⟨Erdos23Certificate100H8SmallGroup2.group, degreePrunedRootSource B 3 0x1⟩,
   ⟨Erdos23Certificate100H8SmallGroup3.group, degreePrunedRootSource B 3 0x3⟩,
   ⟨Erdos23Certificate100H8SmallGroup4.group, degreePrunedRootSource B 4 0x0⟩,
   ⟨Erdos23Certificate100H8SmallGroup5.group, degreePrunedRootSource B 4 0x1⟩,
   ⟨Erdos23Certificate100H8SmallGroup6.group, degreePrunedRootSource B 4 0x1⟩,
   ⟨Erdos23Certificate100H8SmallGroup7.group, degreePrunedRootSource B 4 0x3⟩,
   ⟨Erdos23Certificate100H8SmallGroup8.group, degreePrunedRootSource B 4 0xb⟩,
   ⟨Erdos23Certificate100H8SmallGroup9.group, degreePrunedRootSource B 4 0xc⟩,
   ⟨Erdos23Certificate100H8SmallGroup10.group, degreePrunedRootSource B 4 0xd⟩,
   ⟨Erdos23Certificate100H8SmallGroup11.group, degreePrunedRootSource B 4 0x1e⟩,
   ⟨Erdos23Certificate100H8SmallGroup12.group, degreePrunedRootSource B 5 0x0⟩,
   ⟨Erdos23Certificate100H8SmallGroup13.group, degreePrunedRootSource B 5 0x1⟩,
   ⟨Erdos23Certificate100H8SmallGroup14.group, degreePrunedRootSource B 5 0xb⟩,
   ⟨Erdos23Certificate100H8SmallGroup15.group, degreePrunedRootSource B 5 0xc⟩,
   ⟨Erdos23Certificate100H8SmallGroup16.group, degreePrunedRootSource B 5 0x4b⟩,
   ⟨Erdos23Certificate100H8SmallGroup17.group, degreePrunedRootSource B 5 0x4d⟩,
   ⟨Erdos23Certificate100H8SmallGroup18.group, degreePrunedRootSource B 5 0x5e⟩,
   ⟨Erdos23Certificate100H8SmallGroup19.group, degreePrunedRootSource B 5 0xde⟩,
   ⟨Erdos23Certificate100H8SmallGroup20.group, degreePrunedRootSource B 6 0x1⟩,
   ⟨Erdos23Certificate100H8SmallGroup21.group, degreePrunedRootSource B 6 0x3⟩,
   ⟨Erdos23Certificate100H8SmallGroup22.group, degreePrunedRootSource B 6 0xb⟩,
   ⟨Erdos23Certificate100H8SmallGroup23.group, degreePrunedRootSource B 6 0xc⟩,
   ⟨Erdos23Certificate100H8SmallGroup24.group, degreePrunedRootSource B 6 0xd⟩,
   ⟨Erdos23Certificate100H8SmallGroup25.group, degreePrunedRootSource B 6 0x1e⟩,
   ⟨Erdos23Certificate100H8SmallGroup26.group, degreePrunedRootSource B 6 0x4b⟩,
   ⟨Erdos23Certificate100H8SmallGroup27.group, degreePrunedRootSource B 6 0x4c⟩,
   ⟨Erdos23Certificate100H8SmallGroup28.group, degreePrunedRootSource B 6 0x4d⟩,
   ⟨Erdos23Certificate100H8SmallGroup29.group, degreePrunedRootSource B 6 0x56⟩,
   ⟨Erdos23Certificate100H8SmallGroup30.group, degreePrunedRootSource B 6 0xde⟩,
   ⟨Erdos23Certificate100H8SmallGroup31.group, degreePrunedRootSource B 6 0xec⟩,
   ⟨Erdos23Certificate100H8SmallGroup32.group, degreePrunedRootSource B 6 0x44c⟩,
   ⟨Erdos23Certificate100H8SmallGroup33.group, degreePrunedRootSource B 6 0x454⟩,
   ⟨Erdos23Certificate100H8SmallGroup34.group, degreePrunedRootSource B 6 0x455⟩,
   ⟨Erdos23Certificate100H8SmallGroup35.group, degreePrunedRootSource B 6 0x456⟩,
   ⟨Erdos23Certificate100H8SmallGroup36.group, degreePrunedRootSource B 6 0x45e⟩,
   ⟨Erdos23Certificate100H8SmallGroup37.group, degreePrunedRootSource B 6 0x49e⟩,
   ⟨Erdos23Certificate100H8SmallGroup38.group, degreePrunedRootSource B 6 0x4a0⟩,
   ⟨Erdos23Certificate100H8SmallGroup39.group, degreePrunedRootSource B 6 0x4a1⟩,
   ⟨Erdos23Certificate100H8SmallGroup40.group, degreePrunedRootSource B 6 0x4a3⟩,
   ⟨Erdos23Certificate100H8SmallGroup41.group, degreePrunedRootSource B 6 0x4ac⟩,
   ⟨Erdos23Certificate100H8SmallGroup42.group, degreePrunedRootSource B 6 0x4ad⟩,
   ⟨Erdos23Certificate100H8SmallGroup43.group, degreePrunedRootSource B 6 0x4ec⟩,
   ⟨Erdos23Certificate100H8SmallGroup44.group, degreePrunedRootSource B 6 0xcde⟩,
   ⟨Erdos23Certificate100H8SmallGroup45.group, degreePrunedRootSource B 6 0xce0⟩,
   ⟨Erdos23Certificate100H8SmallGroup46.group, degreePrunedRootSource B 6 0xce2⟩,
   ⟨Erdos23Certificate100H8SmallGroup47.group, degreePrunedRootSource B 6 0xce6⟩,
   ⟨Erdos23Certificate100H8SmallGroup48.group, degreePrunedRootSource B 6 0xcec⟩,
   ⟨Erdos23Certificate100H8SmallGroup49.group, degreePrunedRootSource B 6 0xd70⟩,
   ⟨Erdos23Certificate100H8SmallGroup50.group, degreePrunedRootSource B 6 0xd78⟩,
   ⟨Erdos23Certificate100H8SmallGroup51.group, degreePrunedRootSource B 6 0xdf8⟩,
   ⟨Erdos23Certificate100H8SmallGroup52.group, degreePrunedRootSource B 6 0x1df8⟩]

def groups : List (RootedRowGroup 25 8 100 100) :=
  [Erdos23Certificate100H8SmallGroup0.group.group, Erdos23Certificate100H8SmallGroup1.group.group, Erdos23Certificate100H8SmallGroup2.group.group, Erdos23Certificate100H8SmallGroup3.group.group, Erdos23Certificate100H8SmallGroup4.group.group, Erdos23Certificate100H8SmallGroup5.group.group, Erdos23Certificate100H8SmallGroup6.group.group, Erdos23Certificate100H8SmallGroup7.group.group, Erdos23Certificate100H8SmallGroup8.group.group, Erdos23Certificate100H8SmallGroup9.group.group, Erdos23Certificate100H8SmallGroup10.group.group, Erdos23Certificate100H8SmallGroup11.group.group, Erdos23Certificate100H8SmallGroup12.group.group, Erdos23Certificate100H8SmallGroup13.group.group, Erdos23Certificate100H8SmallGroup14.group.group, Erdos23Certificate100H8SmallGroup15.group.group, Erdos23Certificate100H8SmallGroup16.group.group, Erdos23Certificate100H8SmallGroup17.group.group, Erdos23Certificate100H8SmallGroup18.group.group, Erdos23Certificate100H8SmallGroup19.group.group, Erdos23Certificate100H8SmallGroup20.group.group, Erdos23Certificate100H8SmallGroup21.group.group, Erdos23Certificate100H8SmallGroup22.group.group, Erdos23Certificate100H8SmallGroup23.group.group, Erdos23Certificate100H8SmallGroup24.group.group, Erdos23Certificate100H8SmallGroup25.group.group, Erdos23Certificate100H8SmallGroup26.group.group, Erdos23Certificate100H8SmallGroup27.group.group, Erdos23Certificate100H8SmallGroup28.group.group, Erdos23Certificate100H8SmallGroup29.group.group, Erdos23Certificate100H8SmallGroup30.group.group, Erdos23Certificate100H8SmallGroup31.group.group, Erdos23Certificate100H8SmallGroup32.group.group, Erdos23Certificate100H8SmallGroup33.group.group, Erdos23Certificate100H8SmallGroup34.group.group, Erdos23Certificate100H8SmallGroup35.group.group, Erdos23Certificate100H8SmallGroup36.group.group, Erdos23Certificate100H8SmallGroup37.group.group, Erdos23Certificate100H8SmallGroup38.group.group, Erdos23Certificate100H8SmallGroup39.group.group, Erdos23Certificate100H8SmallGroup40.group.group, Erdos23Certificate100H8SmallGroup41.group.group, Erdos23Certificate100H8SmallGroup42.group.group, Erdos23Certificate100H8SmallGroup43.group.group, Erdos23Certificate100H8SmallGroup44.group.group, Erdos23Certificate100H8SmallGroup45.group.group, Erdos23Certificate100H8SmallGroup46.group.group, Erdos23Certificate100H8SmallGroup47.group.group, Erdos23Certificate100H8SmallGroup48.group.group, Erdos23Certificate100H8SmallGroup49.group.group, Erdos23Certificate100H8SmallGroup50.group.group, Erdos23Certificate100H8SmallGroup51.group.group, Erdos23Certificate100H8SmallGroup52.group.group]

def graphRows := (groups.flatMap RootedRowGroup.plainRows).map fun (weight,row) => (weight,row.graphRow)

def score (B : AdjMatrix 8) : ℤ := evaluateWithCache B (cachedGroups B)

theorem score_eq (B : AdjMatrix 8) : score B = certifiedScore graphRows B := by
  unfold score graphRows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate100H8Small
