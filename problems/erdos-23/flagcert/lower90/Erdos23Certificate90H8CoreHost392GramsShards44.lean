import Erdos23Certificate90H8CoreHost392Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags392_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags392_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 4])]
def tags392_44_2 : List (RootTag 8) := [(1,[1, 6]), (1,[2, 3]), (1,[2, 4])]
def tags392_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[4, 5])]
def shards392_44 : List (List (RootTag 8)) := [tags392_44_0, tags392_44_1, tags392_44_2, tags392_44_3]
theorem shardsOK392_44 : taggedRepresentatives tags392_2 0x1 =
    taggedRepresentatives shards392_44.flatten 0x1 := by decide +kernel

theorem shardValue392_44_0 : orbitGramRoots 25 host392 2
    (taggedRepresentatives tags392_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -99653712865274403548483792987750400 := by
  decide +kernel

theorem shardValue392_44_1 : orbitGramRoots 25 host392 2
    (taggedRepresentatives tags392_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 11770167613111856164055970540748800 := by
  decide +kernel

theorem shardValue392_44_2 : orbitGramRoots 25 host392 2
    (taggedRepresentatives tags392_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -1827356184334318564117954525593600 := by
  decide +kernel

theorem shardValue392_44_3 : orbitGramRoots 25 host392 2
    (taggedRepresentatives tags392_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18101447355110262486102436936089600 := by
  decide +kernel

end Erdos23Certificate90H8Core
