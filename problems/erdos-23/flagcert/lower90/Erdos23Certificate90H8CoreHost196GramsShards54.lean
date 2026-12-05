import Erdos23Certificate90H8CoreHost196Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags196_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0]), (1,[0, 6, 3])]
def tags196_54_1 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[1, 3, 2]), (1,[2, 4, 1]), (1,[1, 7, 2]), (1,[1, 3, 6])]
def tags196_54_2 : List (RootTag 8) := [(1,[1, 5, 4]), (1,[1, 7, 4]), (1,[2, 5, 3]), (1,[2, 4, 6]), (1,[2, 4, 7])]
def tags196_54_3 : List (RootTag 8) := [(1,[2, 5, 7]), (1,[6, 7, 2]), (1,[3, 4, 5]), (1,[3, 4, 6]), (1,[3, 4, 7])]
def tags196_54_4 : List (RootTag 8) := [(1,[5, 6, 3]), (1,[6, 7, 3]), (1,[5, 6, 4]), (1,[6, 7, 4])]
def shards196_54 : List (List (RootTag 8)) := [tags196_54_0, tags196_54_1, tags196_54_2, tags196_54_3, tags196_54_4]
theorem shardsOK196_54 : taggedRepresentatives tags196_3 0x1 =
    taggedRepresentatives shards196_54.flatten 0x1 := by decide +kernel

theorem shardValue196_54_0 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 142372885043189822353515460214784000 := by
  decide +kernel

theorem shardValue196_54_1 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -41304444042214780124011879322419200 := by
  decide +kernel

theorem shardValue196_54_2 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 184563570838007262126878825427763200 := by
  decide +kernel

theorem shardValue196_54_3 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 28042955458588918012150772785152000 := by
  decide +kernel

theorem shardValue196_54_4 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 103878299137530478829704117213593600 := by
  decide +kernel

end Erdos23Certificate90H8Core
