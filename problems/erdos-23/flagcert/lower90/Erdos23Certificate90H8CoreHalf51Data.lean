import Erdos23Certificate90H8CoreTree51Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff51 := orbitCoefficient autos51 treeCoeff51
def halfFast51 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0x0) halfCoeff51

end Erdos23Certificate90H8Core
