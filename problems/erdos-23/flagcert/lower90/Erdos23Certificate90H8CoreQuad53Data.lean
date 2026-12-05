import Erdos23Certificate90H8CoreLeaf53
import FlagReplayQuadraticMoment

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def quadFast53 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 3 128 50 autos53.length (taggedRepresentatives tags 0x0) vectors53 ranks53

end Erdos23Certificate90H8Core
