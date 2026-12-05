import Erdos23Certificate90H8CoreLeaf48
import FlagReplayQuadraticMoment

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def quadFast48 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 3 128 12 autos48.length (taggedRepresentatives tags 0x3) vectors48 ranks48

end Erdos23Certificate90H8Core
