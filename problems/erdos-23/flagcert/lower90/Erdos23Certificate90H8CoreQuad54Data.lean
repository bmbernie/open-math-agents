import Erdos23Certificate90H8CoreLeaf54
import FlagReplayQuadraticMoment

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def quadFast54 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 3 128 32 autos54.length (taggedRepresentatives tags 0x1) vectors54 ranks54

end Erdos23Certificate90H8Core
