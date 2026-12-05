import Erdos23Certificate90H8CoreHost390Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags390_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags390_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags390_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[3, 5])]
def tags390_44_3 : List (RootTag 8) := [(1,[3, 7]), (1,[4, 5]), (1,[6, 7])]
def shards390_44 : List (List (RootTag 8)) := [tags390_44_0, tags390_44_1, tags390_44_2, tags390_44_3]
theorem shardsOK390_44 : taggedRepresentatives tags390_2 0x1 =
    taggedRepresentatives shards390_44.flatten 0x1 := by decide +kernel

theorem shardValue390_44_0 : orbitGramRoots 25 host390 2
    (taggedRepresentatives tags390_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6902283935318523565138012141977600 := by
  decide +kernel

theorem shardValue390_44_1 : orbitGramRoots 25 host390 2
    (taggedRepresentatives tags390_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 9933744071509070464718356237516800 := by
  decide +kernel

theorem shardValue390_44_2 : orbitGramRoots 25 host390 2
    (taggedRepresentatives tags390_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 15165388253775998932059276391219200 := by
  decide +kernel

theorem shardValue390_44_3 : orbitGramRoots 25 host390 2
    (taggedRepresentatives tags390_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -19343991946148044774593411671654400 := by
  decide +kernel

end Erdos23Certificate90H8Core
