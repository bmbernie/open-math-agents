import Erdos23Certificate89H8Matrix48Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Certificate89H8Core

def score48 (B : Matrix 7) (tags : List (RootTag 7)) : Int :=
  halfOrbitGramRoots 25 B 3 (taggedRepresentatives tags 0x0) (orbitCoefficient autos48 indexed48)

end Erdos23Certificate89H7Small
