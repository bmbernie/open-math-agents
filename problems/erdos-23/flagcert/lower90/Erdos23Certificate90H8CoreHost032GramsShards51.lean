import Erdos23Certificate90H8CoreHost032Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags32_51_0 : List (RootTag 8) := [(0,[0, 5, 6, 7]), (0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6])]
def tags32_51_1 : List (RootTag 8) := [(0,[1, 2, 5, 7]), (0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6])]
def tags32_51_2 : List (RootTag 8) := [(0,[1, 4, 5, 7]), (0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7])]
def tags32_51_3 : List (RootTag 8) := [(0,[2, 4, 5, 6]), (0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards32_51 : List (List (RootTag 8)) := [tags32_51_0, tags32_51_1, tags32_51_2, tags32_51_3]
theorem shardsOK32_51 : taggedRepresentatives tags32_4 0x0 =
    taggedRepresentatives shards32_51.flatten 0x0 := by decide +kernel

theorem shardValue32_51_0 : orbitGramRoots 25 host32 4
    (taggedRepresentatives tags32_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -418385739521283416331142255620495360 := by
  decide +kernel

theorem shardValue32_51_1 : orbitGramRoots 25 host32 4
    (taggedRepresentatives tags32_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -637143136969927777006135018476948480 := by
  decide +kernel

theorem shardValue32_51_2 : orbitGramRoots 25 host32 4
    (taggedRepresentatives tags32_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -649111389078778610028695733293460480 := by
  decide +kernel

theorem shardValue32_51_3 : orbitGramRoots 25 host32 4
    (taggedRepresentatives tags32_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -468963010275964313808063101816217600 := by
  decide +kernel

end Erdos23Certificate90H8Core
