import Erdos23Certificate89H8CoreTree4Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def slimHalf4 (B : Matrix 8) (ts : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives ts 0x0)
    (orbitCoefficient autos4 treeCoeff4)

end Erdos23Certificate89H8Core
