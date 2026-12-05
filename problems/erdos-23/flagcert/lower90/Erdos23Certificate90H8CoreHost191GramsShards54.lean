import Erdos23Certificate90H8CoreHost191Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags191_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 2, 3]), (1,[3, 4, 0]), (1,[0, 6, 3]), (1,[0, 7, 3])]
def tags191_54_1 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[0, 7, 4]), (1,[0, 7, 5]), (1,[1, 3, 2]), (1,[2, 4, 1])]
def tags191_54_2 : List (RootTag 8) := [(1,[1, 3, 6]), (1,[1, 3, 7]), (1,[1, 5, 4]), (1,[1, 5, 7]), (1,[2, 5, 3])]
def tags191_54_3 : List (RootTag 8) := [(1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[3, 4, 5]), (1,[3, 4, 6])]
def tags191_54_4 : List (RootTag 8) := [(1,[3, 4, 7]), (1,[5, 6, 3]), (1,[5, 6, 4]), (1,[5, 6, 7])]
def shards191_54 : List (List (RootTag 8)) := [tags191_54_0, tags191_54_1, tags191_54_2, tags191_54_3, tags191_54_4]
theorem shardsOK191_54 : taggedRepresentatives tags191_3 0x1 =
    taggedRepresentatives shards191_54.flatten 0x1 := by decide +kernel

theorem shardValue191_54_0 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 229650757845034100978302651293696000 := by
  decide +kernel

theorem shardValue191_54_1 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 79846876872303139733466217232793600 := by
  decide +kernel

theorem shardValue191_54_2 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 49267126649514252670395619619635200 := by
  decide +kernel

theorem shardValue191_54_3 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -62156572341711477604734009832243200 := by
  decide +kernel

theorem shardValue191_54_4 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 48717265348088387650037288632320000 := by
  decide +kernel

end Erdos23Certificate90H8Core
