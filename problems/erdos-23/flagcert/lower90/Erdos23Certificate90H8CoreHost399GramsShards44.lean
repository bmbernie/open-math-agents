import Erdos23Certificate90H8CoreHost399Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags399_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags399_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 4])]
def tags399_44_2 : List (RootTag 8) := [(1,[1, 6]), (1,[2, 3]), (1,[2, 4])]
def tags399_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[4, 5])]
def tags399_44_4 : List (RootTag 8) := [(1,[6, 7])]
def shards399_44 : List (List (RootTag 8)) := [tags399_44_0, tags399_44_1, tags399_44_2, tags399_44_3, tags399_44_4]
theorem shardsOK399_44 : taggedRepresentatives tags399_2 0x1 =
    taggedRepresentatives shards399_44.flatten 0x1 := by decide +kernel

theorem shardValue399_44_0 : orbitGramRoots 25 host399 2
    (taggedRepresentatives tags399_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -99812475894096172893245793524121600 := by
  decide +kernel

theorem shardValue399_44_1 : orbitGramRoots 25 host399 2
    (taggedRepresentatives tags399_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2559547142985357540531390667161600 := by
  decide +kernel

theorem shardValue399_44_2 : orbitGramRoots 25 host399 2
    (taggedRepresentatives tags399_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1171888353429804907318102612377600 := by
  decide +kernel

theorem shardValue399_44_3 : orbitGramRoots 25 host399 2
    (taggedRepresentatives tags399_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 21437237855357298478830991550054400 := by
  decide +kernel

theorem shardValue399_44_4 : orbitGramRoots 25 host399 2
    (taggedRepresentatives tags399_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = -3086970454481498426466377573990400 := by
  decide +kernel

end Erdos23Certificate90H8Core
