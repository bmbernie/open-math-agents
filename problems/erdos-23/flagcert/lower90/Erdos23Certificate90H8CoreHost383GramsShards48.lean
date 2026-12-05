import Erdos23Certificate90H8CoreHost383Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags383_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[2, 0, 3])]
def tags383_48_1 : List (RootTag 8) := [(3,[2, 0, 4]), (3,[0, 2, 5]), (3,[5, 0, 3]), (3,[5, 0, 4]), (3,[3, 1, 2])]
def tags383_48_2 : List (RootTag 8) := [(3,[4, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[4, 1, 5]), (3,[2, 3, 4])]
def tags383_48_3 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[4, 2, 5]), (3,[5, 3, 4])]
def shards383_48 : List (List (RootTag 8)) := [tags383_48_0, tags383_48_1, tags383_48_2, tags383_48_3]
theorem shardsOK383_48 : taggedRepresentatives tags383_3 0x3 =
    taggedRepresentatives shards383_48.flatten 0x3 := by decide +kernel

theorem shardValue383_48_0 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue383_48_1 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue383_48_2 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue383_48_3 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
