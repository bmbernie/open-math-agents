import Erdos23Certificate90H8CoreHost400Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags400_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags400_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags400_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[7, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 7])]
def tags400_48_3 : List (RootTag 8) := [(3,[7, 0, 6]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4])]
def tags400_48_4 : List (RootTag 8) := [(3,[3, 1, 5]), (3,[1, 3, 6]), (3,[3, 1, 7]), (3,[4, 1, 5]), (3,[1, 4, 6])]
def tags400_48_5 : List (RootTag 8) := [(3,[6, 1, 7]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[3, 2, 7])]
def tags400_48_6 : List (RootTag 8) := [(3,[4, 2, 5]), (3,[2, 4, 6]), (3,[6, 2, 7]), (3,[5, 3, 4]), (3,[3, 5, 7])]
def tags400_48_7 : List (RootTag 8) := [(3,[7, 3, 6])]
def shards400_48 : List (List (RootTag 8)) := [tags400_48_0, tags400_48_1, tags400_48_2, tags400_48_3, tags400_48_4, tags400_48_5, tags400_48_6, tags400_48_7]
theorem shardsOK400_48 : taggedRepresentatives tags400_3 0x3 =
    taggedRepresentatives shards400_48.flatten 0x3 := by decide +kernel

theorem shardValue400_48_0 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 2473770186990970461772073989632000 := by
  decide +kernel

theorem shardValue400_48_1 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 3298360249321293949029431986176000 := by
  decide +kernel

theorem shardValue400_48_2 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 41054306453624867804527168165939200 := by
  decide +kernel

theorem shardValue400_48_3 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 5206770378669169633735196831692800 := by
  decide +kernel

theorem shardValue400_48_4 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 42703486578285514779041884159027200 := by
  decide +kernel

theorem shardValue400_48_5 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 7680540565660140095507270821324800 := by
  decide +kernel

theorem shardValue400_48_6 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 84841613098927934781017459173939200 := by
  decide +kernel

theorem shardValue400_48_7 : orbitGramRoots 25 host400 3
    (taggedRepresentatives tags400_48_7 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 4382180316338846146477838835148800 := by
  decide +kernel

end Erdos23Certificate90H8Core
