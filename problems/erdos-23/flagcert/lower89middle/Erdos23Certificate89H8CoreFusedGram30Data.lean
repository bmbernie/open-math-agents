import Erdos23Certificate89H8Matrix30Data
import FlagReplayGramHalf
import FlagReplayGramSymmetry
import FlagReplayCoreTagged

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

def fusedCoefficient30 := shortcutOrbit 512 autos30 indexed30

def fusedGram30 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 4 (taggedRepresentatives tags 0x1) fusedCoefficient30

end Erdos23Certificate89H8Core
