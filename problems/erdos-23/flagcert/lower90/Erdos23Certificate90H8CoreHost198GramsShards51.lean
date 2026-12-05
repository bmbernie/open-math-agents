import Erdos23Certificate90H8CoreHost198Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags198_51_0 : List (RootTag 8) := [(0,[0, 3, 4, 5]), (0,[0, 3, 4, 6]), (0,[0, 3, 4, 7]), (0,[0, 3, 5, 6]), (0,[0, 3, 5, 7]), (0,[0, 3, 6, 7]), (0,[0, 4, 5, 6]), (0,[0, 4, 5, 7]), (0,[0, 4, 6, 7])]
def tags198_51_1 : List (RootTag 8) := [(0,[0, 5, 6, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6]), (0,[1, 2, 5, 7]), (0,[1, 2, 6, 7]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7])]
def tags198_51_2 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 4, 5, 6]), (0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7])]
def tags198_51_3 : List (RootTag 8) := [(0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards198_51 : List (List (RootTag 8)) := [tags198_51_0, tags198_51_1, tags198_51_2, tags198_51_3]
theorem shardsOK198_51 : taggedRepresentatives tags198_4 0x0 =
    taggedRepresentatives shards198_51.flatten 0x0 := by decide +kernel

theorem shardValue198_51_0 : orbitGramRoots 25 host198 4
    (taggedRepresentatives tags198_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -452515569349462903720043072656773120 := by
  decide +kernel

theorem shardValue198_51_1 : orbitGramRoots 25 host198 4
    (taggedRepresentatives tags198_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -452515569349462903720043072656773120 := by
  decide +kernel

theorem shardValue198_51_2 : orbitGramRoots 25 host198 4
    (taggedRepresentatives tags198_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -783668246155881510174322792546529280 := by
  decide +kernel

theorem shardValue198_51_3 : orbitGramRoots 25 host198 4
    (taggedRepresentatives tags198_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = 100526920799806758776546867264409600 := by
  decide +kernel

end Erdos23Certificate90H8Core
