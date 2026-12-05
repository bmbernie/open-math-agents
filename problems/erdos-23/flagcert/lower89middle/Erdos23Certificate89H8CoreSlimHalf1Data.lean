import Erdos23Certificate89H8Matrix1Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def slimHalf1 (B : Matrix 8) (ts : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives ts 0xc)
    (orbitCoefficient autos1 indexed1)

end Erdos23Certificate89H8Core
