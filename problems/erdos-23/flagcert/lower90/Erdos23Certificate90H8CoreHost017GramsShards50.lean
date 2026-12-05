import Erdos23Certificate90H8CoreHost017Tags
import Erdos23Certificate90H8CoreTree50Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags17_50_0 : List (RootTag 8) := [(13,[0, 1, 6, 4]), (13,[0, 1, 6, 5])]
def shards17_50 : List (List (RootTag 8)) := [tags17_50_0]
theorem shardsOK17_50 : taggedRepresentatives tags17_4 0xd =
    taggedRepresentatives shards17_50.flatten 0xd := by decide +kernel

theorem shardValue17_50_0 : orbitGramRoots 25 host17 4
    (taggedRepresentatives tags17_50_0 0xd) (orbitCoefficient autos50 treeCoeff50) = 211079750052440154288102028584837120 := by
  decide +kernel

end Erdos23Certificate90H8Core
