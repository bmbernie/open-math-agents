import Erdos23Certificate89H8Matrix29Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Certificate89H8Core

def score29 (B : Matrix 7) (tags : List (RootTag 7)) : Int :=
  halfOrbitGramRoots 25 B 3 (taggedRepresentatives tags 0x3) (orbitCoefficient autos29 indexed29)

end Erdos23Certificate89H7Small
