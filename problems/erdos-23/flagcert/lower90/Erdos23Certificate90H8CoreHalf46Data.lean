import Erdos23Certificate90H8CoreTree46Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff46 := orbitCoefficient autos46 treeCoeff46
def halfFast46 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0x3) halfCoeff46

end Erdos23Certificate90H8Core
