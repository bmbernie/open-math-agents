import Erdos23Certificate90H8CoreHost197Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags197_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags197_54_1 : List (RootTag 8) := [(1,[0, 6, 3]), (1,[3, 7, 0]), (1,[0, 6, 4]), (1,[1, 3, 2]), (1,[2, 4, 1])]
def tags197_54_2 : List (RootTag 8) := [(1,[1, 3, 6]), (1,[1, 5, 4]), (1,[1, 5, 7]), (1,[6, 7, 1]), (1,[2, 5, 3])]
def tags197_54_3 : List (RootTag 8) := [(1,[3, 7, 2]), (1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[6, 7, 2])]
def tags197_54_4 : List (RootTag 8) := [(1,[3, 4, 5]), (1,[3, 4, 6]), (1,[5, 6, 3]), (1,[3, 7, 5]), (1,[5, 6, 4])]
def tags197_54_5 : List (RootTag 8) := [(1,[6, 7, 4])]
def shards197_54 : List (List (RootTag 8)) := [tags197_54_0, tags197_54_1, tags197_54_2, tags197_54_3, tags197_54_4, tags197_54_5]
theorem shardsOK197_54 : taggedRepresentatives tags197_3 0x1 =
    taggedRepresentatives shards197_54.flatten 0x1 := by decide +kernel

theorem shardValue197_54_0 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 190040822780532778038351745179648000 := by
  decide +kernel

theorem shardValue197_54_1 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 46653919735019067589291263575654400 := by
  decide +kernel

theorem shardValue197_54_2 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 112160167413870138034294050471936000 := by
  decide +kernel

theorem shardValue197_54_3 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -1785387392410402051051115549491200 := by
  decide +kernel

theorem shardValue197_54_4 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 109940175354267699064540241220403200 := by
  decide +kernel

theorem shardValue197_54_5 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_54_5 0x1) (shortcutOrbit 128 autos54 coefficient54) = -14243305934501376243056358182092800 := by
  decide +kernel

end Erdos23Certificate90H8Core
