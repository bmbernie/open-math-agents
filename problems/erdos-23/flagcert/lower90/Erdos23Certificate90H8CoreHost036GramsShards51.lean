import Erdos23Certificate90H8CoreHost036Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags36_51_0 : List (RootTag 8) := [(0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 5, 6]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 5, 6])]
def tags36_51_1 : List (RootTag 8) := [(0,[1, 4, 5, 6]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6]), (0,[2, 4, 5, 7])]
def tags36_51_2 : List (RootTag 8) := [(0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards36_51 : List (List (RootTag 8)) := [tags36_51_0, tags36_51_1, tags36_51_2]
theorem shardsOK36_51 : taggedRepresentatives tags36_4 0x0 =
    taggedRepresentatives shards36_51.flatten 0x0 := by decide +kernel

theorem shardValue36_51_0 : orbitGramRoots 25 host36 4
    (taggedRepresentatives tags36_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = 1147962179198741570970219809897379840 := by
  decide +kernel

theorem shardValue36_51_1 : orbitGramRoots 25 host36 4
    (taggedRepresentatives tags36_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -566544954890433118540937289738762240 := by
  decide +kernel

theorem shardValue36_51_2 : orbitGramRoots 25 host36 4
    (taggedRepresentatives tags36_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = 154080465374401886140906192066713600 := by
  decide +kernel

end Erdos23Certificate90H8Core
