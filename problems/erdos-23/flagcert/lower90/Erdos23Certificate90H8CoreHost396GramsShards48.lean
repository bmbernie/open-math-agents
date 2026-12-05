import Erdos23Certificate90H8CoreHost396Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags396_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags396_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6]), (3,[5, 0, 3])]
def tags396_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[5, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2])]
def tags396_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6]), (3,[4, 1, 5]), (3,[1, 4, 6])]
def tags396_48_4 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6])]
def tags396_48_5 : List (RootTag 8) := [(3,[5, 3, 4]), (3,[5, 3, 7]), (3,[5, 4, 7])]
def shards396_48 : List (List (RootTag 8)) := [tags396_48_0, tags396_48_1, tags396_48_2, tags396_48_3, tags396_48_4, tags396_48_5]
theorem shardsOK396_48 : taggedRepresentatives tags396_3 0x3 =
    taggedRepresentatives shards396_48.flatten 0x3 := by decide +kernel

theorem shardValue396_48_0 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -58966124934460459979902507403673600 := by
  decide +kernel

theorem shardValue396_48_1 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -58966124934460459979902507403673600 := by
  decide +kernel

theorem shardValue396_48_2 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 5734332537990573536591358124800000 := by
  decide +kernel

theorem shardValue396_48_3 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -117932249868920919959805014807347200 := by
  decide +kernel

theorem shardValue396_48_4 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -117932249868920919959805014807347200 := by
  decide +kernel

theorem shardValue396_48_5 : orbitGramRoots 25 host396 3
    (taggedRepresentatives tags396_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 11468665075981147073182716249600000 := by
  decide +kernel

end Erdos23Certificate90H8Core
