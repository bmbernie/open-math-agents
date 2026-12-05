import Erdos23Certificate90H8CoreHost383Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags383_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags383_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[2, 3])]
def tags383_44_2 : List (RootTag 8) := [(1,[2, 4]), (1,[3, 5]), (1,[4, 5])]
def tags383_44_3 : List (RootTag 8) := [(1,[6, 7])]
def shards383_44 : List (List (RootTag 8)) := [tags383_44_0, tags383_44_1, tags383_44_2, tags383_44_3]
theorem shardsOK383_44 : taggedRepresentatives tags383_2 0x1 =
    taggedRepresentatives shards383_44.flatten 0x1 := by decide +kernel

theorem shardValue383_44_0 : orbitGramRoots 25 host383 2
    (taggedRepresentatives tags383_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 30343105777549173050517282540748800 := by
  decide +kernel

theorem shardValue383_44_1 : orbitGramRoots 25 host383 2
    (taggedRepresentatives tags383_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 30343105777549173050517282540748800 := by
  decide +kernel

theorem shardValue383_44_2 : orbitGramRoots 25 host383 2
    (taggedRepresentatives tags383_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 30343105777549173050517282540748800 := by
  decide +kernel

theorem shardValue383_44_3 : orbitGramRoots 25 host383 2
    (taggedRepresentatives tags383_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
