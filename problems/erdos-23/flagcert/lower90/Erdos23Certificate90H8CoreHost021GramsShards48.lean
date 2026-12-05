import Erdos23Certificate90H8CoreHost021Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags21_48_0 : List (RootTag 8) := [(3,[0, 1, 4]), (3,[0, 1, 5]), (3,[0, 4, 5]), (3,[2, 3, 6]), (3,[2, 3, 7])]
def tags21_48_1 : List (RootTag 8) := [(3,[2, 6, 7])]
def shards21_48 : List (List (RootTag 8)) := [tags21_48_0, tags21_48_1]
theorem shardsOK21_48 : taggedRepresentatives tags21_3 0x3 =
    taggedRepresentatives shards21_48.flatten 0x3 := by decide +kernel

theorem shardValue21_48_0 : orbitGramRoots 25 host21 3
    (taggedRepresentatives tags21_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue21_48_1 : orbitGramRoots 25 host21 3
    (taggedRepresentatives tags21_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
