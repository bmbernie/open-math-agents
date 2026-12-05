import Erdos23Certificate89H8Matrix49Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Certificate89H8Core

def score49 (B : Matrix 7) (tags : List (RootTag 7)) : Int :=
  halfOrbitGramRoots 25 B 2 (taggedRepresentatives tags 0x0) (orbitCoefficient autos49 indexed49)

end Erdos23Certificate89H7Small
