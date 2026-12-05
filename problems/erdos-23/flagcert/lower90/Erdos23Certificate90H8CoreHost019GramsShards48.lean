import Erdos23Certificate90H8CoreHost019Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags19_48_0 : List (RootTag 8) := [(3,[0, 1, 4]), (3,[0, 1, 5]), (3,[1, 0, 6]), (3,[0, 4, 5]), (3,[6, 1, 7])]
def shards19_48 : List (List (RootTag 8)) := [tags19_48_0]
theorem shardsOK19_48 : taggedRepresentatives tags19_3 0x3 =
    taggedRepresentatives shards19_48.flatten 0x3 := by decide +kernel

theorem shardValue19_48_0 : orbitGramRoots 25 host19 3
    (taggedRepresentatives tags19_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -11306152127412115769680167915878400 := by
  decide +kernel

end Erdos23Certificate90H8Core
