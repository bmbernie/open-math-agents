import Erdos23Certificate90H8CoreTree38Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff38 := orbitCoefficient autos38 treeCoeff38
def halfFast38 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0x1e) halfCoeff38

end Erdos23Certificate90H8Core
