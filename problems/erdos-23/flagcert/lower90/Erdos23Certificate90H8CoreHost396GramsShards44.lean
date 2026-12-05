import Erdos23Certificate90H8CoreHost396Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags396_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags396_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags396_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[2, 6])]
def tags396_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5]), (1,[5, 7])]
def shards396_44 : List (List (RootTag 8)) := [tags396_44_0, tags396_44_1, tags396_44_2, tags396_44_3]
theorem shardsOK396_44 : taggedRepresentatives tags396_2 0x1 =
    taggedRepresentatives shards396_44.flatten 0x1 := by decide +kernel

theorem shardValue396_44_0 : orbitGramRoots 25 host396 2
    (taggedRepresentatives tags396_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 9172120368181247851190464895385600 := by
  decide +kernel

theorem shardValue396_44_1 : orbitGramRoots 25 host396 2
    (taggedRepresentatives tags396_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2137192754102655576177819244953600 := by
  decide +kernel

theorem shardValue396_44_2 : orbitGramRoots 25 host396 2
    (taggedRepresentatives tags396_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2137192754102655576177819244953600 := by
  decide +kernel

theorem shardValue396_44_3 : orbitGramRoots 25 host396 2
    (taggedRepresentatives tags396_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 16752247893838950208963180815974400 := by
  decide +kernel

end Erdos23Certificate90H8Core
