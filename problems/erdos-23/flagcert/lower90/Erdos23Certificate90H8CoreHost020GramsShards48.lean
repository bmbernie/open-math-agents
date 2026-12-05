import Erdos23Certificate90H8CoreHost020Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags20_48_0 : List (RootTag 8) := [(3,[0, 1, 4]), (3,[0, 1, 5]), (3,[0, 4, 5]), (3,[2, 3, 6])]
def shards20_48 : List (List (RootTag 8)) := [tags20_48_0]
theorem shardsOK20_48 : taggedRepresentatives tags20_3 0x3 =
    taggedRepresentatives shards20_48.flatten 0x3 := by decide +kernel

theorem shardValue20_48_0 : orbitGramRoots 25 host20 3
    (taggedRepresentatives tags20_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
