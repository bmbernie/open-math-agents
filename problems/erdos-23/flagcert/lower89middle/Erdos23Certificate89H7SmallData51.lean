import Erdos23Certificate89H8Matrix51Data
import FlagReplayGramHalf
import FlagReplayCoreTagged

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Certificate89H8Core

def score51 (B : Matrix 7) (tags : List (RootTag 7)) : Int :=
  halfOrbitGramRoots 25 B 2 (taggedRepresentatives tags 0x1) (orbitCoefficient autos51 indexed51)

end Erdos23Certificate89H7Small
