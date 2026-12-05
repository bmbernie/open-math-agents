import Erdos23Certificate90H8CoreHost022Tags
import Erdos23Certificate90H8CorePack51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags22_51_0 : List (RootTag 8) := [(0,[1, 2, 4, 5]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 5, 6]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7]), (0,[1, 4, 6, 7])]
def tags22_51_1 : List (RootTag 8) := [(0,[1, 5, 6, 7]), (0,[2, 4, 5, 7]), (0,[3, 4, 5, 6]), (0,[4, 5, 6, 7])]
def shards22_51 : List (List (RootTag 8)) := [tags22_51_0, tags22_51_1]
theorem shardsOK22_51 : taggedRepresentatives tags22_4 0x0 =
    taggedRepresentatives shards22_51.flatten 0x0 := by decide +kernel

theorem shardValue22_51_0 : orbitGramRoots 25 host22 4
    (taggedRepresentatives tags22_51_0 0x0) (orbitCoefficient autos51 packCoeff51) = 173547424477272082696043318121400320 := by
  decide +kernel

theorem shardValue22_51_1 : orbitGramRoots 25 host22 4
    (taggedRepresentatives tags22_51_1 0x0) (orbitCoefficient autos51 packCoeff51) = -63687415022352729628946853744875520 := by
  decide +kernel

end Erdos23Certificate90H8Core
