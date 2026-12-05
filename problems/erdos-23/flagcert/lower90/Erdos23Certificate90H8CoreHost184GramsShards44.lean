import Erdos23Certificate90H8CoreHost184Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags184_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 4])]
def tags184_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 3])]
def tags184_44_2 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 7]), (1,[4, 5])]
def tags184_44_3 : List (RootTag 8) := [(1,[4, 6]), (1,[5, 7]), (1,[6, 7])]
def shards184_44 : List (List (RootTag 8)) := [tags184_44_0, tags184_44_1, tags184_44_2, tags184_44_3]
theorem shardsOK184_44 : taggedRepresentatives tags184_2 0x1 =
    taggedRepresentatives shards184_44.flatten 0x1 := by decide +kernel

theorem shardValue184_44_0 : orbitGramRoots 25 host184 2
    (taggedRepresentatives tags184_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 31955953427988417870482032253337600 := by
  decide +kernel

theorem shardValue184_44_1 : orbitGramRoots 25 host184 2
    (taggedRepresentatives tags184_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 31955953427988417870482032253337600 := by
  decide +kernel

theorem shardValue184_44_2 : orbitGramRoots 25 host184 2
    (taggedRepresentatives tags184_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 31955953427988417870482032253337600 := by
  decide +kernel

theorem shardValue184_44_3 : orbitGramRoots 25 host184 2
    (taggedRepresentatives tags184_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 31955953427988417870482032253337600 := by
  decide +kernel

end Erdos23Certificate90H8Core
