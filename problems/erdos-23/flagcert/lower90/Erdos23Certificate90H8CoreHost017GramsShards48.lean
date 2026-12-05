import Erdos23Certificate90H8CoreHost017Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags17_48_0 : List (RootTag 8) := [(3,[0, 1, 4]), (3,[0, 1, 5]), (3,[1, 0, 6]), (3,[0, 4, 5]), (3,[2, 3, 7])]
def shards17_48 : List (List (RootTag 8)) := [tags17_48_0]
theorem shardsOK17_48 : taggedRepresentatives tags17_3 0x3 =
    taggedRepresentatives shards17_48.flatten 0x3 := by decide +kernel

theorem shardValue17_48_0 : orbitGramRoots 25 host17 3
    (taggedRepresentatives tags17_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 87239404745409589370427050789529600 := by
  decide +kernel

end Erdos23Certificate90H8Core
