import Erdos23Certificate90H8CoreHost184Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags184_54_0 : List (RootTag 8) := [(1,[0, 1, 6]), (1,[0, 1, 7]), (1,[0, 2, 5]), (1,[0, 2, 7]), (1,[0, 4, 3])]
def tags184_54_1 : List (RootTag 8) := [(1,[3, 7, 0]), (1,[0, 4, 7]), (1,[5, 7, 0]), (1,[6, 7, 0]), (1,[1, 5, 2])]
def tags184_54_2 : List (RootTag 8) := [(1,[2, 6, 1]), (1,[1, 3, 4]), (1,[1, 3, 6]), (1,[4, 6, 1]), (1,[1, 5, 6])]
def tags184_54_3 : List (RootTag 8) := [(1,[6, 7, 1]), (1,[2, 3, 4]), (1,[2, 3, 5]), (1,[4, 5, 2]), (1,[2, 6, 5])]
def tags184_54_4 : List (RootTag 8) := [(1,[5, 7, 2]), (1,[4, 5, 3]), (1,[4, 6, 3]), (1,[3, 7, 4])]
def shards184_54 : List (List (RootTag 8)) := [tags184_54_0, tags184_54_1, tags184_54_2, tags184_54_3, tags184_54_4]
theorem shardsOK184_54 : taggedRepresentatives tags184_3 0x1 =
    taggedRepresentatives shards184_54.flatten 0x1 := by decide +kernel

theorem shardValue184_54_0 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 36977823419224760023759949611008000 := by
  decide +kernel

theorem shardValue184_54_1 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 36977823419224760023759949611008000 := by
  decide +kernel

theorem shardValue184_54_2 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 36977823419224760023759949611008000 := by
  decide +kernel

theorem shardValue184_54_3 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 36977823419224760023759949611008000 := by
  decide +kernel

theorem shardValue184_54_4 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 29582258735379808019007959688806400 := by
  decide +kernel

end Erdos23Certificate90H8Core
