import Erdos23Certificate89H8Matrix21Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def slimHalf21 (B : Matrix 8) (ts : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives ts 0xd)
    (orbitCoefficient autos21 indexed21)

end Erdos23Certificate89H8Core
