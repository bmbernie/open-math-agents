import Erdos23Certificate90H8CoreHost401Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags401_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags401_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags401_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[2, 6])]
def tags401_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5]), (1,[5, 7])]
def tags401_44_4 : List (RootTag 8) := [(1,[6, 7])]
def shards401_44 : List (List (RootTag 8)) := [tags401_44_0, tags401_44_1, tags401_44_2, tags401_44_3, tags401_44_4]
theorem shardsOK401_44 : taggedRepresentatives tags401_2 0x1 =
    taggedRepresentatives shards401_44.flatten 0x1 := by decide +kernel

theorem shardValue401_44_0 : orbitGramRoots 25 host401 2
    (taggedRepresentatives tags401_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 8600731757519070658061981270016000 := by
  decide +kernel

theorem shardValue401_44_1 : orbitGramRoots 25 host401 2
    (taggedRepresentatives tags401_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6556228020415924127961266464358400 := by
  decide +kernel

theorem shardValue401_44_2 : orbitGramRoots 25 host401 2
    (taggedRepresentatives tags401_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6556228020415924127961266464358400 := by
  decide +kernel

theorem shardValue401_44_3 : orbitGramRoots 25 host401 2
    (taggedRepresentatives tags401_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 5592810543864695962485821772595200 := by
  decide +kernel

theorem shardValue401_44_4 : orbitGramRoots 25 host401 2
    (taggedRepresentatives tags401_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4818489638248532454132033168998400 := by
  decide +kernel

end Erdos23Certificate90H8Core
