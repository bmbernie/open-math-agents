import Erdos23Certificate90H8CoreHost199Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags199_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 5]), (1,[0, 1, 6]), (1,[0, 1, 7]), (1,[0, 2, 4])]
def tags199_54_1 : List (RootTag 8) := [(1,[0, 2, 5]), (1,[0, 2, 6]), (1,[0, 2, 7]), (1,[4, 5, 0]), (1,[1, 3, 4])]
def tags199_54_2 : List (RootTag 8) := [(1,[1, 3, 5]), (1,[1, 3, 6]), (1,[1, 3, 7]), (1,[4, 5, 1]), (1,[2, 3, 4])]
def tags199_54_3 : List (RootTag 8) := [(1,[2, 3, 5]), (1,[2, 3, 6]), (1,[2, 3, 7]), (1,[4, 5, 2]), (1,[4, 5, 3])]
def tags199_54_4 : List (RootTag 8) := [(1,[4, 5, 6]), (1,[4, 5, 7])]
def shards199_54 : List (List (RootTag 8)) := [tags199_54_0, tags199_54_1, tags199_54_2, tags199_54_3, tags199_54_4]
theorem shardsOK199_54 : taggedRepresentatives tags199_3 0x1 =
    taggedRepresentatives shards199_54.flatten 0x1 := by decide +kernel

theorem shardValue199_54_0 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = -167378266149403750061481778898534400 := by
  decide +kernel

theorem shardValue199_54_1 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -61667544134372527824840830169907200 := by
  decide +kernel

theorem shardValue199_54_2 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -61667544134372527824840830169907200 := by
  decide +kernel

theorem shardValue199_54_3 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 44043177880658694411800118558720000 := by
  decide +kernel

theorem shardValue199_54_4 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 17695812142787353520751582452121600 := by
  decide +kernel

end Erdos23Certificate90H8Core
