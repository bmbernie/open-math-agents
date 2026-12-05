import Erdos23Certificate90H8CoreHost018Tags
import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags18_50_0 : List (RootTag 8) := [(13,[0, 1, 6, 4]), (13,[0, 4, 7, 1]), (13,[0, 1, 6, 5]), (13,[0, 4, 7, 5])]
def shards18_50 : List (List (RootTag 8)) := [tags18_50_0]
theorem shardsOK18_50 : taggedRepresentatives tags18_4 0xd =
    taggedRepresentatives shards18_50.flatten 0xd := by decide +kernel

theorem shardValue18_50_0 : orbitGramRoots 25 host18 4
    (taggedRepresentatives tags18_50_0 0xd) (orbitCoefficient autos50 treeCoeff50) = 330638569636556746738400278349168640 := by
  decide +kernel

end Erdos23Certificate90H8Core
