import Erdos23Certificate90H8CoreHost388Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags388_54_0 : List (RootTag 8) := [(1,[0, 1, 7]), (1,[0, 2, 7]), (1,[0, 6, 3]), (1,[0, 6, 4]), (1,[0, 5, 7])]
def tags388_54_1 : List (RootTag 8) := [(1,[1, 3, 6]), (1,[1, 3, 7]), (1,[1, 4, 6]), (1,[1, 4, 7]), (1,[6, 7, 1])]
def tags388_54_2 : List (RootTag 8) := [(1,[2, 3, 6]), (1,[2, 3, 7]), (1,[2, 4, 6]), (1,[2, 4, 7]), (1,[6, 7, 2])]
def tags388_54_3 : List (RootTag 8) := [(1,[3, 5, 6]), (1,[3, 5, 7]), (1,[6, 7, 3]), (1,[4, 5, 6]), (1,[4, 5, 7])]
def tags388_54_4 : List (RootTag 8) := [(1,[6, 7, 4]), (1,[6, 7, 5])]
def shards388_54 : List (List (RootTag 8)) := [tags388_54_0, tags388_54_1, tags388_54_2, tags388_54_3, tags388_54_4]
theorem shardsOK388_54 : taggedRepresentatives tags388_3 0x1 =
    taggedRepresentatives shards388_54.flatten 0x1 := by decide +kernel

theorem shardValue388_54_0 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = -180123340623053442295705103794176000 := by
  decide +kernel

theorem shardValue388_54_1 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -43393914651209926103656330228531200 := by
  decide +kernel

theorem shardValue388_54_2 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -43393914651209926103656330228531200 := by
  decide +kernel

theorem shardValue388_54_3 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 34879985899123084924474602204364800 := by
  decide +kernel

theorem shardValue388_54_4 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 55859359299738984529454534035046400 := by
  decide +kernel

end Erdos23Certificate90H8Core
