import Erdos23Certificate90H8CoreHost389Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags389_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags389_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags389_44_2 : List (RootTag 8) := [(1,[1, 7]), (1,[2, 3]), (1,[2, 4])]
def tags389_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5]), (1,[6, 7])]
def shards389_44 : List (List (RootTag 8)) := [tags389_44_0, tags389_44_1, tags389_44_2, tags389_44_3]
theorem shardsOK389_44 : taggedRepresentatives tags389_2 0x1 =
    taggedRepresentatives shards389_44.flatten 0x1 := by decide +kernel

theorem shardValue389_44_0 : orbitGramRoots 25 host389 2
    (taggedRepresentatives tags389_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -49161530741511414648201844919500800 := by
  decide +kernel

theorem shardValue389_44_1 : orbitGramRoots 25 host389 2
    (taggedRepresentatives tags389_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2559547142985357540531390667161600 := by
  decide +kernel

theorem shardValue389_44_2 : orbitGramRoots 25 host389 2
    (taggedRepresentatives tags389_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 17427484464782574978436458450124800 := by
  decide +kernel

theorem shardValue389_44_3 : orbitGramRoots 25 host389 2
    (taggedRepresentatives tags389_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4102515051108383866251398764953600 := by
  decide +kernel

end Erdos23Certificate90H8Core
