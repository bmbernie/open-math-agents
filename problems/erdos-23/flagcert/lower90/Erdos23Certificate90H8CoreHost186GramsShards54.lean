import Erdos23Certificate90H8CoreHost186Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags186_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 6]), (1,[0, 2, 3]), (1,[3, 4, 0]), (1,[3, 6, 0])]
def tags186_54_1 : List (RootTag 8) := [(1,[0, 7, 3]), (1,[0, 7, 4]), (1,[0, 7, 5]), (1,[0, 7, 6]), (1,[1, 3, 2])]
def tags186_54_2 : List (RootTag 8) := [(1,[2, 4, 1]), (1,[2, 6, 1]), (1,[1, 3, 7]), (1,[1, 5, 4]), (1,[1, 5, 6])]
def tags186_54_3 : List (RootTag 8) := [(1,[1, 5, 7]), (1,[2, 5, 3]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[2, 6, 7])]
def tags186_54_4 : List (RootTag 8) := [(1,[3, 4, 5]), (1,[3, 4, 7]), (1,[3, 6, 5]), (1,[3, 6, 7])]
def shards186_54 : List (List (RootTag 8)) := [tags186_54_0, tags186_54_1, tags186_54_2, tags186_54_3, tags186_54_4]
theorem shardsOK186_54 : taggedRepresentatives tags186_3 0x1 =
    taggedRepresentatives shards186_54.flatten 0x1 := by decide +kernel

theorem shardValue186_54_0 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 122097589099528614362046798048460800 := by
  decide +kernel

theorem shardValue186_54_1 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 149940639510337565923006513845043200 := by
  decide +kernel

theorem shardValue186_54_2 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -82303693966639410993730469014732800 := by
  decide +kernel

theorem shardValue186_54_3 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -185417369807449700468166749577216000 := by
  decide +kernel

theorem shardValue186_54_4 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 48050718946872421261831957433548800 := by
  decide +kernel

end Erdos23Certificate90H8Core
