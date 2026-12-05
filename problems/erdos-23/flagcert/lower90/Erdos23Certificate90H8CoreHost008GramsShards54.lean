import Erdos23Certificate90H8CoreHost008Tags
import Erdos23Certificate90H8CoreLeaf54

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags8_54_0 : List (RootTag 8) := [(1,[0, 1, 2]), (1,[0, 1, 3]), (1,[0, 1, 4]), (1,[0, 1, 5]), (1,[0, 1, 7])]
def tags8_54_1 : List (RootTag 8) := [(1,[2, 3, 0]), (1,[0, 6, 2]), (1,[2, 7, 0]), (1,[0, 6, 3]), (1,[4, 5, 0])]
def tags8_54_2 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[0, 6, 5]), (1,[0, 6, 7]), (1,[2, 3, 1]), (1,[2, 7, 1])]
def tags8_54_3 : List (RootTag 8) := [(1,[4, 5, 1]), (1,[2, 3, 4]), (1,[2, 3, 5]), (1,[2, 3, 6]), (1,[4, 5, 2])]
def tags8_54_4 : List (RootTag 8) := [(1,[2, 7, 4]), (1,[2, 7, 5]), (1,[2, 7, 6]), (1,[4, 5, 3]), (1,[4, 5, 6])]
def tags8_54_5 : List (RootTag 8) := [(1,[4, 5, 7])]
def shards8_54 : List (List (RootTag 8)) := [tags8_54_0, tags8_54_1, tags8_54_2, tags8_54_3, tags8_54_4, tags8_54_5]
theorem shardsOK8_54 : taggedRepresentatives tags8_3 0x1 =
    taggedRepresentatives shards8_54.flatten 0x1 := by decide +kernel

theorem shardValue8_54_0 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_0 0x1) (orbitCoefficient autos54 coefficient54) = -83556695344258441533235025829888000 := by
  decide +kernel

theorem shardValue8_54_1 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_1 0x1) (orbitCoefficient autos54 coefficient54) = 258960937428489909862826836077772800 := by
  decide +kernel

theorem shardValue8_54_2 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_2 0x1) (orbitCoefficient autos54 coefficient54) = -186698847989736901776483956441088000 := by
  decide +kernel

theorem shardValue8_54_3 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_3 0x1) (orbitCoefficient autos54 coefficient54) = -15544010559593883205648219860172800 := by
  decide +kernel

theorem shardValue8_54_4 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_4 0x1) (orbitCoefficient autos54 coefficient54) = -76073270142325586789535149732659200 := by
  decide +kernel

theorem shardValue8_54_5 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_54_5 0x1) (orbitCoefficient autos54 coefficient54) = 22051275120829091104618145557708800 := by
  decide +kernel

end Erdos23Certificate90H8Core
