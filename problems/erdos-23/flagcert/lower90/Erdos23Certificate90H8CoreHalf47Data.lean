import Erdos23Certificate90H8CoreTree47Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff47 := orbitCoefficient autos47 treeCoeff47
def halfFast47 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0xb) halfCoeff47

end Erdos23Certificate90H8Core
