import Erdos23Certificate90H8CoreHost192Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags192_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0]), (1,[0, 6, 3])]
def tags192_54_1 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[0, 6, 7]), (1,[1, 3, 2]), (1,[2, 4, 1]), (1,[1, 7, 2])]
def tags192_54_2 : List (RootTag 8) := [(1,[1, 3, 6]), (1,[1, 5, 4]), (1,[1, 7, 4]), (1,[1, 7, 6]), (1,[2, 5, 3])]
def tags192_54_3 : List (RootTag 8) := [(1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[3, 4, 5]), (1,[3, 4, 6])]
def tags192_54_4 : List (RootTag 8) := [(1,[3, 4, 7]), (1,[5, 6, 3]), (1,[5, 6, 4]), (1,[5, 6, 7])]
def shards192_54 : List (List (RootTag 8)) := [tags192_54_0, tags192_54_1, tags192_54_2, tags192_54_3, tags192_54_4]
theorem shardsOK192_54 : taggedRepresentatives tags192_3 0x1 =
    taggedRepresentatives shards192_54.flatten 0x1 := by decide +kernel

theorem shardValue192_54_0 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 118327517995155349264969449553920000 := by
  decide +kernel

theorem shardValue192_54_1 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -97462338060019473430235784629452800 := by
  decide +kernel

theorem shardValue192_54_2 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 201000646177264913909913213434265600 := by
  decide +kernel

theorem shardValue192_54_3 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -72829267542966255904004856982732800 := by
  decide +kernel

theorem shardValue192_54_4 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 19795922013663149477917816170086400 := by
  decide +kernel

end Erdos23Certificate90H8Core
