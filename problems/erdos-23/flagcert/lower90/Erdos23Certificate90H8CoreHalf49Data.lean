import Erdos23Certificate90H8CoreTree49Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff49 := orbitCoefficient autos49 treeCoeff49
def halfFast49 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0x1) halfCoeff49

end Erdos23Certificate90H8Core
