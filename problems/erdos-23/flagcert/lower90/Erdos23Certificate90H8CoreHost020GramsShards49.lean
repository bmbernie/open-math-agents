import Erdos23Certificate90H8CoreHost020Tags
import Erdos23Certificate90H8CoreTree49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags20_49_0 : List (RootTag 8) := [(1,[0, 1, 2, 7]), (1,[0, 1, 3, 6]), (1,[0, 1, 3, 7]), (1,[0, 1, 6, 7]), (1,[2, 3, 0, 7]), (1,[0, 4, 2, 7]), (1,[0, 5, 2, 7]), (1,[2, 6, 0, 7]), (1,[0, 4, 3, 6])]
def tags20_49_1 : List (RootTag 8) := [(1,[0, 4, 3, 7]), (1,[0, 5, 3, 6]), (1,[0, 5, 3, 7]), (1,[0, 4, 6, 7]), (1,[0, 5, 6, 7]), (1,[2, 3, 1, 4]), (1,[2, 3, 1, 5]), (1,[2, 3, 1, 7]), (1,[2, 6, 1, 4])]
def tags20_49_2 : List (RootTag 8) := [(1,[2, 6, 1, 5]), (1,[2, 6, 1, 7]), (1,[2, 3, 4, 5]), (1,[2, 3, 4, 7]), (1,[2, 3, 5, 7]), (1,[2, 6, 4, 5]), (1,[2, 6, 4, 7]), (1,[2, 6, 5, 7])]
def shards20_49 : List (List (RootTag 8)) := [tags20_49_0, tags20_49_1, tags20_49_2]
theorem shardsOK20_49 : taggedRepresentatives tags20_4 0x1 =
    taggedRepresentatives shards20_49.flatten 0x1 := by decide +kernel

theorem shardValue20_49_0 : orbitGramRoots 25 host20 4
    (taggedRepresentatives tags20_49_0 0x1) (orbitCoefficient autos49 treeCoeff49) = 2267502345520961445483590255627612160 := by
  decide +kernel

theorem shardValue20_49_1 : orbitGramRoots 25 host20 4
    (taggedRepresentatives tags20_49_1 0x1) (orbitCoefficient autos49 treeCoeff49) = 1356786809915365131930429748352225280 := by
  decide +kernel

theorem shardValue20_49_2 : orbitGramRoots 25 host20 4
    (taggedRepresentatives tags20_49_2 0x1) (orbitCoefficient autos49 treeCoeff49) = 1106646964215236352246101837116538880 := by
  decide +kernel

end Erdos23Certificate90H8Core
