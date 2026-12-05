import Erdos23Certificate90H8CoreLeaf44
import FlagReplayQuadraticMoment

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def quadFast44 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  gramSquareScore 25 B 2 32 6 autos44.length (taggedRepresentatives tags 0x1) vectors44 ranks44

end Erdos23Certificate90H8Core
