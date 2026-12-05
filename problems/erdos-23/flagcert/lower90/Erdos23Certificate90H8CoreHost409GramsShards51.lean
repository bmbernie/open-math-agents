import Erdos23Certificate90H8CoreHost409Tags
import Erdos23Certificate90H8CorePack51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags409_51_0 : List (RootTag 8) := [(0,[0, 3, 4, 7]), (0,[1, 2, 5, 6])]
def shards409_51 : List (List (RootTag 8)) := [tags409_51_0]
theorem shardsOK409_51 : taggedRepresentatives tags409_4 0x0 =
    taggedRepresentatives shards409_51.flatten 0x0 := by decide +kernel

theorem shardValue409_51_0 : orbitGramRoots 25 host409 4
    (taggedRepresentatives tags409_51_0 0x0) (orbitCoefficient autos51 packCoeff51) = 172283065800035093181021912750489600 := by
  decide +kernel

end Erdos23Certificate90H8Core
