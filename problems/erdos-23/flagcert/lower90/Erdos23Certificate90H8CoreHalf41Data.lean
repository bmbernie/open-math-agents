import Erdos23Certificate90H8CoreTree41Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff41 := orbitCoefficient autos41 treeCoeff41
def halfFast41 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0xc) halfCoeff41

end Erdos23Certificate90H8Core
