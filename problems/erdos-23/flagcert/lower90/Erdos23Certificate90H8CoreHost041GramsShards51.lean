import Erdos23Certificate90H8CoreHost041Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags41_51_0 : List (RootTag 8) := [(0,[0, 5, 6, 7]), (0,[1, 2, 3, 4]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 6, 7]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7])]
def tags41_51_1 : List (RootTag 8) := [(0,[1, 3, 6, 7]), (0,[1, 4, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6])]
def tags41_51_2 : List (RootTag 8) := [(0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards41_51 : List (List (RootTag 8)) := [tags41_51_0, tags41_51_1, tags41_51_2]
theorem shardsOK41_51 : taggedRepresentatives tags41_4 0x0 =
    taggedRepresentatives shards41_51.flatten 0x0 := by decide +kernel

theorem shardValue41_51_0 : orbitGramRoots 25 host41 4
    (taggedRepresentatives tags41_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = 360860143299768373439546224515563520 := by
  decide +kernel

theorem shardValue41_51_1 : orbitGramRoots 25 host41 4
    (taggedRepresentatives tags41_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -5293208966450953797249066951413760 := by
  decide +kernel

theorem shardValue41_51_2 : orbitGramRoots 25 host41 4
    (taggedRepresentatives tags41_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = 15903097740465870762695740990064640 := by
  decide +kernel

end Erdos23Certificate90H8Core
