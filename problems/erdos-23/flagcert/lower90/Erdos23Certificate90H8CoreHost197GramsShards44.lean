import Erdos23Certificate90H8CoreHost197Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags197_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags197_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags197_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[3, 4]), (1,[3, 7])]
def tags197_44_3 : List (RootTag 8) := [(1,[5, 6]), (1,[6, 7])]
def shards197_44 : List (List (RootTag 8)) := [tags197_44_0, tags197_44_1, tags197_44_2, tags197_44_3]
theorem shardsOK197_44 : taggedRepresentatives tags197_2 0x1 =
    taggedRepresentatives shards197_44.flatten 0x1 := by decide +kernel

theorem shardValue197_44_0 : orbitGramRoots 25 host197 2
    (taggedRepresentatives tags197_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 32181663012072263359802147119104000 := by
  decide +kernel

theorem shardValue197_44_1 : orbitGramRoots 25 host197 2
    (taggedRepresentatives tags197_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18028729824002900633016168756019200 := by
  decide +kernel

theorem shardValue197_44_2 : orbitGramRoots 25 host197 2
    (taggedRepresentatives tags197_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2847304321175300312266254552268800 := by
  decide +kernel

theorem shardValue197_44_3 : orbitGramRoots 25 host197 2
    (taggedRepresentatives tags197_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6689819854876290480650899228262400 := by
  decide +kernel

end Erdos23Certificate90H8Core
