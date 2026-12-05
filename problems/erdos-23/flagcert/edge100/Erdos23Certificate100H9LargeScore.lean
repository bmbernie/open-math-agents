import Erdos23Certificate100H9LargePart000
import Erdos23Certificate100H9LargePart010
import Erdos23Certificate100H9LargePart020
import Erdos23Certificate100H9LargePart030
import Erdos23Certificate100H9LargePart040
import Erdos23Certificate100H9LargePart050
import Erdos23Certificate100H9LargePart060
import Erdos23Certificate100H9LargePart070
import Erdos23Certificate100H9LargePart080
import Erdos23Certificate100H9LargePart090
import Erdos23Certificate100H9LargePart100

namespace Erdos23Certificate100H9Large
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def cache (A : AdjMatrix 9) : List (EvaluatedRootCache A 25 100 100) :=
  [⟨Erdos23Certificate100H9LargeGroup000.group, degreePrunedRootSource A 7 0x0⟩,
   ⟨Erdos23Certificate100H9LargeGroup001.group, degreePrunedRootSource A 7 0x1⟩,
   ⟨Erdos23Certificate100H9LargeGroup002.group, degreePrunedRootSource A 7 0x3⟩,
   ⟨Erdos23Certificate100H9LargeGroup003.group, degreePrunedRootSource A 7 0xb⟩,
   ⟨Erdos23Certificate100H9LargeGroup004.group, degreePrunedRootSource A 7 0xc⟩,
   ⟨Erdos23Certificate100H9LargeGroup005.group, degreePrunedRootSource A 7 0xd⟩,
   ⟨Erdos23Certificate100H9LargeGroup006.group, degreePrunedRootSource A 7 0x1e⟩,
   ⟨Erdos23Certificate100H9LargeGroup007.group, degreePrunedRootSource A 7 0x4b⟩,
   ⟨Erdos23Certificate100H9LargeGroup008.group, degreePrunedRootSource A 7 0x4c⟩,
   ⟨Erdos23Certificate100H9LargeGroup009.group, degreePrunedRootSource A 7 0x4d⟩,
   ⟨Erdos23Certificate100H9LargeGroup010.group, degreePrunedRootSource A 7 0x56⟩,
   ⟨Erdos23Certificate100H9LargeGroup011.group, degreePrunedRootSource A 7 0x5e⟩,
   ⟨Erdos23Certificate100H9LargeGroup012.group, degreePrunedRootSource A 7 0xde⟩,
   ⟨Erdos23Certificate100H9LargeGroup013.group, degreePrunedRootSource A 7 0xec⟩,
   ⟨Erdos23Certificate100H9LargeGroup014.group, degreePrunedRootSource A 7 0x44b⟩,
   ⟨Erdos23Certificate100H9LargeGroup015.group, degreePrunedRootSource A 7 0x44c⟩,
   ⟨Erdos23Certificate100H9LargeGroup016.group, degreePrunedRootSource A 7 0x44d⟩,
   ⟨Erdos23Certificate100H9LargeGroup017.group, degreePrunedRootSource A 7 0x454⟩,
   ⟨Erdos23Certificate100H9LargeGroup018.group, degreePrunedRootSource A 7 0x455⟩,
   ⟨Erdos23Certificate100H9LargeGroup019.group, degreePrunedRootSource A 7 0x456⟩,
   ⟨Erdos23Certificate100H9LargeGroup020.group, degreePrunedRootSource A 7 0x45e⟩,
   ⟨Erdos23Certificate100H9LargeGroup021.group, degreePrunedRootSource A 7 0x49e⟩,
   ⟨Erdos23Certificate100H9LargeGroup022.group, degreePrunedRootSource A 7 0x4a0⟩,
   ⟨Erdos23Certificate100H9LargeGroup023.group, degreePrunedRootSource A 7 0x4a1⟩,
   ⟨Erdos23Certificate100H9LargeGroup024.group, degreePrunedRootSource A 7 0x4a3⟩,
   ⟨Erdos23Certificate100H9LargeGroup025.group, degreePrunedRootSource A 7 0x4ac⟩,
   ⟨Erdos23Certificate100H9LargeGroup026.group, degreePrunedRootSource A 7 0x4ad⟩,
   ⟨Erdos23Certificate100H9LargeGroup027.group, degreePrunedRootSource A 7 0x4de⟩,
   ⟨Erdos23Certificate100H9LargeGroup028.group, degreePrunedRootSource A 7 0x4ec⟩,
   ⟨Erdos23Certificate100H9LargeGroup029.group, degreePrunedRootSource A 7 0xcde⟩,
   ⟨Erdos23Certificate100H9LargeGroup030.group, degreePrunedRootSource A 7 0xce0⟩,
   ⟨Erdos23Certificate100H9LargeGroup031.group, degreePrunedRootSource A 7 0xce2⟩,
   ⟨Erdos23Certificate100H9LargeGroup032.group, degreePrunedRootSource A 7 0xce6⟩,
   ⟨Erdos23Certificate100H9LargeGroup033.group, degreePrunedRootSource A 7 0xcec⟩,
   ⟨Erdos23Certificate100H9LargeGroup034.group, degreePrunedRootSource A 7 0xd70⟩,
   ⟨Erdos23Certificate100H9LargeGroup035.group, degreePrunedRootSource A 7 0xd78⟩,
   ⟨Erdos23Certificate100H9LargeGroup036.group, degreePrunedRootSource A 7 0xdf8⟩,
   ⟨Erdos23Certificate100H9LargeGroup037.group, degreePrunedRootSource A 7 0x1df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup038.group, degreePrunedRootSource A 7 0x844b⟩,
   ⟨Erdos23Certificate100H9LargeGroup039.group, degreePrunedRootSource A 7 0x844c⟩,
   ⟨Erdos23Certificate100H9LargeGroup040.group, degreePrunedRootSource A 7 0x844d⟩,
   ⟨Erdos23Certificate100H9LargeGroup041.group, degreePrunedRootSource A 7 0x8454⟩,
   ⟨Erdos23Certificate100H9LargeGroup042.group, degreePrunedRootSource A 7 0x8455⟩,
   ⟨Erdos23Certificate100H9LargeGroup043.group, degreePrunedRootSource A 7 0x8456⟩,
   ⟨Erdos23Certificate100H9LargeGroup044.group, degreePrunedRootSource A 7 0x845e⟩,
   ⟨Erdos23Certificate100H9LargeGroup045.group, degreePrunedRootSource A 7 0x8496⟩,
   ⟨Erdos23Certificate100H9LargeGroup046.group, degreePrunedRootSource A 7 0x849e⟩,
   ⟨Erdos23Certificate100H9LargeGroup047.group, degreePrunedRootSource A 7 0x84a0⟩,
   ⟨Erdos23Certificate100H9LargeGroup048.group, degreePrunedRootSource A 7 0x84a1⟩,
   ⟨Erdos23Certificate100H9LargeGroup049.group, degreePrunedRootSource A 7 0x84a3⟩,
   ⟨Erdos23Certificate100H9LargeGroup050.group, degreePrunedRootSource A 7 0x84a4⟩,
   ⟨Erdos23Certificate100H9LargeGroup051.group, degreePrunedRootSource A 7 0x84a5⟩,
   ⟨Erdos23Certificate100H9LargeGroup052.group, degreePrunedRootSource A 7 0x84ac⟩,
   ⟨Erdos23Certificate100H9LargeGroup053.group, degreePrunedRootSource A 7 0x84ad⟩,
   ⟨Erdos23Certificate100H9LargeGroup054.group, degreePrunedRootSource A 7 0x84de⟩,
   ⟨Erdos23Certificate100H9LargeGroup055.group, degreePrunedRootSource A 7 0x84ec⟩,
   ⟨Erdos23Certificate100H9LargeGroup056.group, degreePrunedRootSource A 7 0x85b0⟩,
   ⟨Erdos23Certificate100H9LargeGroup057.group, degreePrunedRootSource A 7 0x85b1⟩,
   ⟨Erdos23Certificate100H9LargeGroup058.group, degreePrunedRootSource A 7 0x85b3⟩,
   ⟨Erdos23Certificate100H9LargeGroup059.group, degreePrunedRootSource A 7 0x88de⟩,
   ⟨Erdos23Certificate100H9LargeGroup060.group, degreePrunedRootSource A 7 0x88e0⟩,
   ⟨Erdos23Certificate100H9LargeGroup061.group, degreePrunedRootSource A 7 0x88e2⟩,
   ⟨Erdos23Certificate100H9LargeGroup062.group, degreePrunedRootSource A 7 0x88e6⟩,
   ⟨Erdos23Certificate100H9LargeGroup063.group, degreePrunedRootSource A 7 0x88ec⟩,
   ⟨Erdos23Certificate100H9LargeGroup064.group, degreePrunedRootSource A 7 0x8938⟩,
   ⟨Erdos23Certificate100H9LargeGroup065.group, degreePrunedRootSource A 7 0x8970⟩,
   ⟨Erdos23Certificate100H9LargeGroup066.group, degreePrunedRootSource A 7 0x8971⟩,
   ⟨Erdos23Certificate100H9LargeGroup067.group, degreePrunedRootSource A 7 0x8978⟩,
   ⟨Erdos23Certificate100H9LargeGroup068.group, degreePrunedRootSource A 7 0x89f8⟩,
   ⟨Erdos23Certificate100H9LargeGroup069.group, degreePrunedRootSource A 7 0x8cde⟩,
   ⟨Erdos23Certificate100H9LargeGroup070.group, degreePrunedRootSource A 7 0x8ce0⟩,
   ⟨Erdos23Certificate100H9LargeGroup071.group, degreePrunedRootSource A 7 0x8ce2⟩,
   ⟨Erdos23Certificate100H9LargeGroup072.group, degreePrunedRootSource A 7 0x8ce4⟩,
   ⟨Erdos23Certificate100H9LargeGroup073.group, degreePrunedRootSource A 7 0x8ce6⟩,
   ⟨Erdos23Certificate100H9LargeGroup074.group, degreePrunedRootSource A 7 0x8cec⟩,
   ⟨Erdos23Certificate100H9LargeGroup075.group, degreePrunedRootSource A 7 0x8d70⟩,
   ⟨Erdos23Certificate100H9LargeGroup076.group, degreePrunedRootSource A 7 0x8d78⟩,
   ⟨Erdos23Certificate100H9LargeGroup077.group, degreePrunedRootSource A 7 0x8db0⟩,
   ⟨Erdos23Certificate100H9LargeGroup078.group, degreePrunedRootSource A 7 0x8db2⟩,
   ⟨Erdos23Certificate100H9LargeGroup079.group, degreePrunedRootSource A 7 0x8db8⟩,
   ⟨Erdos23Certificate100H9LargeGroup080.group, degreePrunedRootSource A 7 0x8df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup081.group, degreePrunedRootSource A 7 0x99f8⟩,
   ⟨Erdos23Certificate100H9LargeGroup082.group, degreePrunedRootSource A 7 0x9df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup083.group, degreePrunedRootSource A 7 0x18cde⟩,
   ⟨Erdos23Certificate100H9LargeGroup084.group, degreePrunedRootSource A 7 0x18ce0⟩,
   ⟨Erdos23Certificate100H9LargeGroup085.group, degreePrunedRootSource A 7 0x18ce2⟩,
   ⟨Erdos23Certificate100H9LargeGroup086.group, degreePrunedRootSource A 7 0x18ce6⟩,
   ⟨Erdos23Certificate100H9LargeGroup087.group, degreePrunedRootSource A 7 0x18cec⟩,
   ⟨Erdos23Certificate100H9LargeGroup088.group, degreePrunedRootSource A 7 0x18d38⟩,
   ⟨Erdos23Certificate100H9LargeGroup089.group, degreePrunedRootSource A 7 0x18d68⟩,
   ⟨Erdos23Certificate100H9LargeGroup090.group, degreePrunedRootSource A 7 0x18d6c⟩,
   ⟨Erdos23Certificate100H9LargeGroup091.group, degreePrunedRootSource A 7 0x18d70⟩,
   ⟨Erdos23Certificate100H9LargeGroup092.group, degreePrunedRootSource A 7 0x18d78⟩,
   ⟨Erdos23Certificate100H9LargeGroup093.group, degreePrunedRootSource A 7 0x18df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup094.group, degreePrunedRootSource A 7 0x19256⟩,
   ⟨Erdos23Certificate100H9LargeGroup095.group, degreePrunedRootSource A 7 0x195b8⟩,
   ⟨Erdos23Certificate100H9LargeGroup096.group, degreePrunedRootSource A 7 0x195f8⟩,
   ⟨Erdos23Certificate100H9LargeGroup097.group, degreePrunedRootSource A 7 0x19604⟩,
   ⟨Erdos23Certificate100H9LargeGroup098.group, degreePrunedRootSource A 7 0x1960c⟩,
   ⟨Erdos23Certificate100H9LargeGroup099.group, degreePrunedRootSource A 7 0x19654⟩,
   ⟨Erdos23Certificate100H9LargeGroup100.group, degreePrunedRootSource A 7 0x196a0⟩,
   ⟨Erdos23Certificate100H9LargeGroup101.group, degreePrunedRootSource A 7 0x196a8⟩,
   ⟨Erdos23Certificate100H9LargeGroup102.group, degreePrunedRootSource A 7 0x196ac⟩,
   ⟨Erdos23Certificate100H9LargeGroup103.group, degreePrunedRootSource A 7 0x19df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup104.group, degreePrunedRootSource A 7 0x19ee0⟩,
   ⟨Erdos23Certificate100H9LargeGroup105.group, degreePrunedRootSource A 7 0x39df8⟩,
   ⟨Erdos23Certificate100H9LargeGroup106.group, degreePrunedRootSource A 7 0x39e70⟩]

def groups : List (RootedRowGroup 25 9 100 100) :=
  [Erdos23Certificate100H9LargeGroup000.group.group, Erdos23Certificate100H9LargeGroup001.group.group, Erdos23Certificate100H9LargeGroup002.group.group, Erdos23Certificate100H9LargeGroup003.group.group, Erdos23Certificate100H9LargeGroup004.group.group, Erdos23Certificate100H9LargeGroup005.group.group, Erdos23Certificate100H9LargeGroup006.group.group, Erdos23Certificate100H9LargeGroup007.group.group, Erdos23Certificate100H9LargeGroup008.group.group, Erdos23Certificate100H9LargeGroup009.group.group, Erdos23Certificate100H9LargeGroup010.group.group, Erdos23Certificate100H9LargeGroup011.group.group, Erdos23Certificate100H9LargeGroup012.group.group, Erdos23Certificate100H9LargeGroup013.group.group, Erdos23Certificate100H9LargeGroup014.group.group, Erdos23Certificate100H9LargeGroup015.group.group, Erdos23Certificate100H9LargeGroup016.group.group, Erdos23Certificate100H9LargeGroup017.group.group, Erdos23Certificate100H9LargeGroup018.group.group, Erdos23Certificate100H9LargeGroup019.group.group, Erdos23Certificate100H9LargeGroup020.group.group, Erdos23Certificate100H9LargeGroup021.group.group, Erdos23Certificate100H9LargeGroup022.group.group, Erdos23Certificate100H9LargeGroup023.group.group, Erdos23Certificate100H9LargeGroup024.group.group, Erdos23Certificate100H9LargeGroup025.group.group, Erdos23Certificate100H9LargeGroup026.group.group, Erdos23Certificate100H9LargeGroup027.group.group, Erdos23Certificate100H9LargeGroup028.group.group, Erdos23Certificate100H9LargeGroup029.group.group, Erdos23Certificate100H9LargeGroup030.group.group, Erdos23Certificate100H9LargeGroup031.group.group, Erdos23Certificate100H9LargeGroup032.group.group, Erdos23Certificate100H9LargeGroup033.group.group, Erdos23Certificate100H9LargeGroup034.group.group, Erdos23Certificate100H9LargeGroup035.group.group, Erdos23Certificate100H9LargeGroup036.group.group, Erdos23Certificate100H9LargeGroup037.group.group, Erdos23Certificate100H9LargeGroup038.group.group, Erdos23Certificate100H9LargeGroup039.group.group, Erdos23Certificate100H9LargeGroup040.group.group, Erdos23Certificate100H9LargeGroup041.group.group, Erdos23Certificate100H9LargeGroup042.group.group, Erdos23Certificate100H9LargeGroup043.group.group, Erdos23Certificate100H9LargeGroup044.group.group, Erdos23Certificate100H9LargeGroup045.group.group, Erdos23Certificate100H9LargeGroup046.group.group, Erdos23Certificate100H9LargeGroup047.group.group, Erdos23Certificate100H9LargeGroup048.group.group, Erdos23Certificate100H9LargeGroup049.group.group, Erdos23Certificate100H9LargeGroup050.group.group, Erdos23Certificate100H9LargeGroup051.group.group, Erdos23Certificate100H9LargeGroup052.group.group, Erdos23Certificate100H9LargeGroup053.group.group, Erdos23Certificate100H9LargeGroup054.group.group, Erdos23Certificate100H9LargeGroup055.group.group, Erdos23Certificate100H9LargeGroup056.group.group, Erdos23Certificate100H9LargeGroup057.group.group, Erdos23Certificate100H9LargeGroup058.group.group, Erdos23Certificate100H9LargeGroup059.group.group, Erdos23Certificate100H9LargeGroup060.group.group, Erdos23Certificate100H9LargeGroup061.group.group, Erdos23Certificate100H9LargeGroup062.group.group, Erdos23Certificate100H9LargeGroup063.group.group, Erdos23Certificate100H9LargeGroup064.group.group, Erdos23Certificate100H9LargeGroup065.group.group, Erdos23Certificate100H9LargeGroup066.group.group, Erdos23Certificate100H9LargeGroup067.group.group, Erdos23Certificate100H9LargeGroup068.group.group, Erdos23Certificate100H9LargeGroup069.group.group, Erdos23Certificate100H9LargeGroup070.group.group, Erdos23Certificate100H9LargeGroup071.group.group, Erdos23Certificate100H9LargeGroup072.group.group, Erdos23Certificate100H9LargeGroup073.group.group, Erdos23Certificate100H9LargeGroup074.group.group, Erdos23Certificate100H9LargeGroup075.group.group, Erdos23Certificate100H9LargeGroup076.group.group, Erdos23Certificate100H9LargeGroup077.group.group, Erdos23Certificate100H9LargeGroup078.group.group, Erdos23Certificate100H9LargeGroup079.group.group, Erdos23Certificate100H9LargeGroup080.group.group, Erdos23Certificate100H9LargeGroup081.group.group, Erdos23Certificate100H9LargeGroup082.group.group, Erdos23Certificate100H9LargeGroup083.group.group, Erdos23Certificate100H9LargeGroup084.group.group, Erdos23Certificate100H9LargeGroup085.group.group, Erdos23Certificate100H9LargeGroup086.group.group, Erdos23Certificate100H9LargeGroup087.group.group, Erdos23Certificate100H9LargeGroup088.group.group, Erdos23Certificate100H9LargeGroup089.group.group, Erdos23Certificate100H9LargeGroup090.group.group, Erdos23Certificate100H9LargeGroup091.group.group, Erdos23Certificate100H9LargeGroup092.group.group, Erdos23Certificate100H9LargeGroup093.group.group, Erdos23Certificate100H9LargeGroup094.group.group, Erdos23Certificate100H9LargeGroup095.group.group, Erdos23Certificate100H9LargeGroup096.group.group, Erdos23Certificate100H9LargeGroup097.group.group, Erdos23Certificate100H9LargeGroup098.group.group, Erdos23Certificate100H9LargeGroup099.group.group, Erdos23Certificate100H9LargeGroup100.group.group, Erdos23Certificate100H9LargeGroup101.group.group, Erdos23Certificate100H9LargeGroup102.group.group, Erdos23Certificate100H9LargeGroup103.group.group, Erdos23Certificate100H9LargeGroup104.group.group, Erdos23Certificate100H9LargeGroup105.group.group, Erdos23Certificate100H9LargeGroup106.group.group]

def rows : List (ℕ × GraphRow 25 9 100 100) :=
  (groups.flatMap RootedRowGroup.plainRows).map fun (w,r) => (w,r.graphRow)

def score (A : AdjMatrix 9) : ℤ := evaluateWithCache A (cache A)

theorem score_eq (A : AdjMatrix 9) : score A = certifiedScore rows A := by
  unfold score rows
  rw [evaluateWithCache_eq, cachedGroupedScoreExec_eq, ← groupedScoreExec_eq]
  rfl

end Erdos23Certificate100H9Large
