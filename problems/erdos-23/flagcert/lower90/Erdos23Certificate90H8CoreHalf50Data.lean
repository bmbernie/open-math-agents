import Erdos23Certificate90H8CoreTree50Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff50 := orbitCoefficient autos50 treeCoeff50
def halfFast50 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0xd) halfCoeff50

end Erdos23Certificate90H8Core
