import Erdos23Certificate90H8CoreHost381Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags381_54_0 : List (RootTag 8) := [(1,[0, 1, 6]), (1,[0, 2, 6]), (1,[0, 7, 3]), (1,[0, 5, 4]), (1,[4, 6, 0])]
def tags381_54_1 : List (RootTag 8) := [(1,[0, 7, 4]), (1,[1, 3, 6]), (1,[1, 3, 7]), (1,[1, 4, 5]), (1,[1, 4, 7])]
def tags381_54_2 : List (RootTag 8) := [(1,[5, 6, 1]), (1,[6, 7, 1]), (1,[2, 3, 6]), (1,[2, 3, 7]), (1,[2, 4, 5])]
def tags381_54_3 : List (RootTag 8) := [(1,[2, 4, 7]), (1,[5, 6, 2]), (1,[6, 7, 2]), (1,[3, 5, 4]), (1,[4, 6, 3])]
def tags381_54_4 : List (RootTag 8) := [(1,[3, 5, 7]), (1,[6, 7, 3])]
def shards381_54 : List (List (RootTag 8)) := [tags381_54_0, tags381_54_1, tags381_54_2, tags381_54_3, tags381_54_4]
theorem shardsOK381_54 : taggedRepresentatives tags381_3 0x1 =
    taggedRepresentatives shards381_54.flatten 0x1 := by decide +kernel

theorem shardValue381_54_0 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 137866118214186188263272428509593600 := by
  decide +kernel

theorem shardValue381_54_1 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 47765469494341338033890192641228800 := by
  decide +kernel

theorem shardValue381_54_2 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 173569731340076528609832712445952000 := by
  decide +kernel

theorem shardValue381_54_3 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 165630781434239211982454794557849600 := by
  decide +kernel

theorem shardValue381_54_4 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 5501974680279126019010627267788800 := by
  decide +kernel

end Erdos23Certificate90H8Core
