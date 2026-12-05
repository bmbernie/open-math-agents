import Erdos23Certificate90H8CoreHost183Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags183_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags183_54_1 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[4, 7, 0]), (1,[0, 6, 5]), (1,[5, 7, 0]), (1,[1, 3, 2])]
def tags183_54_2 : List (RootTag 8) := [(1,[2, 4, 1]), (1,[1, 3, 7]), (1,[1, 5, 4]), (1,[4, 7, 1]), (1,[1, 5, 6])]
def tags183_54_3 : List (RootTag 8) := [(1,[6, 7, 1]), (1,[2, 5, 3]), (1,[3, 6, 2]), (1,[2, 4, 6]), (1,[2, 5, 6])]
def tags183_54_4 : List (RootTag 8) := [(1,[6, 7, 2]), (1,[3, 4, 5]), (1,[3, 6, 5]), (1,[5, 7, 3])]
def shards183_54 : List (List (RootTag 8)) := [tags183_54_0, tags183_54_1, tags183_54_2, tags183_54_3, tags183_54_4]
theorem shardsOK183_54 : taggedRepresentatives tags183_3 0x1 =
    taggedRepresentatives shards183_54.flatten 0x1 := by decide +kernel

theorem shardValue183_54_0 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 93866099196248804875448408894668800 := by
  decide +kernel

theorem shardValue183_54_1 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 84038401773020103058413201147494400 := by
  decide +kernel

theorem shardValue183_54_2 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 84038401773020103058413201147494400 := by
  decide +kernel

theorem shardValue183_54_3 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 103693796619477506692483616641843200 := by
  decide +kernel

theorem shardValue183_54_4 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 69196260903061822810137602467430400 := by
  decide +kernel

end Erdos23Certificate90H8Core
