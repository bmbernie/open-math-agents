import Erdos23Certificate90H8CoreHost045Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags45_54_0 : List (RootTag 8) := [(1,[0, 1, 7]), (1,[0, 2, 5]), (1,[0, 2, 6]), (1,[0, 2, 7]), (1,[0, 3, 5])]
def tags45_54_1 : List (RootTag 8) := [(1,[0, 3, 6]), (1,[0, 3, 7]), (1,[0, 4, 5]), (1,[0, 4, 6]), (1,[0, 4, 7])]
def tags45_54_2 : List (RootTag 8) := [(1,[5, 7, 0]), (1,[1, 5, 2]), (1,[1, 6, 2]), (1,[1, 5, 3]), (1,[1, 6, 3])]
def tags45_54_3 : List (RootTag 8) := [(1,[1, 5, 4]), (1,[1, 6, 4]), (1,[1, 6, 7]), (1,[5, 7, 2]), (1,[5, 7, 3])]
def tags45_54_4 : List (RootTag 8) := [(1,[5, 7, 4]), (1,[5, 7, 6])]
def shards45_54 : List (List (RootTag 8)) := [tags45_54_0, tags45_54_1, tags45_54_2, tags45_54_3, tags45_54_4]
theorem shardsOK45_54 : taggedRepresentatives tags45_3 0x1 =
    taggedRepresentatives shards45_54.flatten 0x1 := by decide +kernel

theorem shardValue45_54_0 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 78303474589187999826090598249267200 := by
  decide +kernel

theorem shardValue45_54_1 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -65684613141590824631040560205004800 := by
  decide +kernel

theorem shardValue45_54_2 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -165297176325725084523033278703206400 := by
  decide +kernel

theorem shardValue45_54_3 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -70390197919899400394262532320460800 := by
  decide +kernel

theorem shardValue45_54_4 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -11766526644882186205333502032281600 := by
  decide +kernel

end Erdos23Certificate90H8Core
