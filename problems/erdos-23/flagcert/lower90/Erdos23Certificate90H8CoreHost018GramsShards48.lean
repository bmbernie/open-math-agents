import Erdos23Certificate90H8CoreHost018Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags18_48_0 : List (RootTag 8) := [(3,[0, 1, 4]), (3,[0, 1, 5]), (3,[1, 0, 6]), (3,[0, 4, 5]), (3,[4, 0, 7])]
def shards18_48 : List (List (RootTag 8)) := [tags18_48_0]
theorem shardsOK18_48 : taggedRepresentatives tags18_3 0x3 =
    taggedRepresentatives shards18_48.flatten 0x3 := by decide +kernel

theorem shardValue18_48_0 : orbitGramRoots 25 host18 3
    (taggedRepresentatives tags18_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 71399222801965216393380533593497600 := by
  decide +kernel

end Erdos23Certificate90H8Core
