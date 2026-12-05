import Erdos23Certificate90H8CoreHost022Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags22_54_0 : List (RootTag 8) := [(1,[0, 1, 2]), (1,[0, 1, 3]), (1,[0, 1, 6]), (1,[0, 1, 7]), (1,[2, 3, 0])]
def tags22_54_1 : List (RootTag 8) := [(1,[0, 4, 2]), (1,[0, 5, 2]), (1,[2, 6, 0]), (1,[0, 4, 3]), (1,[0, 5, 3])]
def tags22_54_2 : List (RootTag 8) := [(1,[3, 7, 0]), (1,[0, 4, 6]), (1,[0, 4, 7]), (1,[0, 5, 6]), (1,[0, 5, 7])]
def tags22_54_3 : List (RootTag 8) := [(1,[2, 3, 1]), (1,[2, 6, 1]), (1,[3, 7, 1]), (1,[2, 3, 4]), (1,[2, 3, 5])]
def tags22_54_4 : List (RootTag 8) := [(1,[2, 6, 4]), (1,[2, 6, 5]), (1,[2, 6, 7]), (1,[3, 7, 4]), (1,[3, 7, 5])]
def tags22_54_5 : List (RootTag 8) := [(1,[3, 7, 6])]
def shards22_54 : List (List (RootTag 8)) := [tags22_54_0, tags22_54_1, tags22_54_2, tags22_54_3, tags22_54_4, tags22_54_5]
theorem shardsOK22_54 : taggedRepresentatives tags22_3 0x1 =
    taggedRepresentatives shards22_54.flatten 0x1 := by decide +kernel

theorem shardValue22_54_0 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 10943650021149734983855262569267200 := by
  decide +kernel

theorem shardValue22_54_1 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 113940746599380470520923969401651200 := by
  decide +kernel

theorem shardValue22_54_2 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -180649915794437878315712838972211200 := by
  decide +kernel

theorem shardValue22_54_3 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -102395517593698690894905961881600000 := by
  decide +kernel

theorem shardValue22_54_4 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -57022890886078880108580279469670400 := by
  decide +kernel

theorem shardValue22_54_5 : orbitGramRoots 25 host22 3
    (taggedRepresentatives tags22_54_5 0x1) (shortcutOrbit 128 autos54 coefficient54) = 4649022667710573162115672704614400 := by
  decide +kernel

end Erdos23Certificate90H8Core
