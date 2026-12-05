import Erdos23Certificate90H8CoreHost196Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags196_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags196_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[1, 7])]
def tags196_44_2 : List (RootTag 8) := [(1,[2, 4]), (1,[2, 5]), (1,[3, 4])]
def tags196_44_3 : List (RootTag 8) := [(1,[5, 6]), (1,[6, 7])]
def shards196_44 : List (List (RootTag 8)) := [tags196_44_0, tags196_44_1, tags196_44_2, tags196_44_3]
theorem shardsOK196_44 : taggedRepresentatives tags196_2 0x1 =
    taggedRepresentatives shards196_44.flatten 0x1 := by decide +kernel

theorem shardValue196_44_0 : orbitGramRoots 25 host196 2
    (taggedRepresentatives tags196_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 23697300513973348435641332259225600 := by
  decide +kernel

theorem shardValue196_44_1 : orbitGramRoots 25 host196 2
    (taggedRepresentatives tags196_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -3158680265275574677135184805888000 := by
  decide +kernel

theorem shardValue196_44_2 : orbitGramRoots 25 host196 2
    (taggedRepresentatives tags196_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -18064683858297606675299847718502400 := by
  decide +kernel

theorem shardValue196_44_3 : orbitGramRoots 25 host196 2
    (taggedRepresentatives tags196_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 7403495585709670387009431183360000 := by
  decide +kernel

end Erdos23Certificate90H8Core
