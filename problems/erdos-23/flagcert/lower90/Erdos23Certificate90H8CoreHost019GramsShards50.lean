import Erdos23Certificate90H8CoreHost019Tags
import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags19_50_0 : List (RootTag 8) := [(13,[0, 1, 6, 4]), (13,[0, 1, 6, 5]), (13,[1, 6, 7, 0])]
def shards19_50 : List (List (RootTag 8)) := [tags19_50_0]
theorem shardsOK19_50 : taggedRepresentatives tags19_4 0xd =
    taggedRepresentatives shards19_50.flatten 0xd := by decide +kernel

theorem shardValue19_50_0 : orbitGramRoots 25 host19 4
    (taggedRepresentatives tags19_50_0 0xd) (orbitCoefficient autos50 treeCoeff50) = 366969832269483562681266596724940800 := by
  decide +kernel

end Erdos23Certificate90H8Core
