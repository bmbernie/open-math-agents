import Erdos23Certificate90H8CoreHost405Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags405_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags405_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags405_48_2 : List (RootTag 8) := [(3,[2, 0, 7]), (3,[5, 0, 3]), (3,[6, 0, 3]), (3,[5, 0, 4]), (3,[6, 0, 4])]
def tags405_48_3 : List (RootTag 8) := [(3,[0, 5, 6]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[7, 1, 2]), (3,[1, 3, 4])]
def tags405_48_4 : List (RootTag 8) := [(3,[3, 1, 5]), (3,[3, 1, 6]), (3,[1, 3, 7]), (3,[4, 1, 5]), (3,[4, 1, 6])]
def tags405_48_5 : List (RootTag 8) := [(3,[1, 4, 7]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[3, 2, 6]), (3,[2, 3, 7])]
def tags405_48_6 : List (RootTag 8) := [(3,[4, 2, 5]), (3,[4, 2, 6]), (3,[2, 4, 7]), (3,[5, 3, 4]), (3,[6, 3, 4])]
def tags405_48_7 : List (RootTag 8) := [(3,[3, 5, 6]), (3,[4, 5, 6])]
def shards405_48 : List (List (RootTag 8)) := [tags405_48_0, tags405_48_1, tags405_48_2, tags405_48_3, tags405_48_4, tags405_48_5, tags405_48_6, tags405_48_7]
theorem shardsOK405_48 : taggedRepresentatives tags405_3 0x3 =
    taggedRepresentatives shards405_48.flatten 0x3 := by decide +kernel

theorem shardValue405_48_0 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 3046004423631856024202399921971200 := by
  decide +kernel

theorem shardValue405_48_1 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -41062943170969598462453581201459200 := by
  decide +kernel

theorem shardValue405_48_2 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -44108947594601454486655981123430400 := by
  decide +kernel

theorem shardValue405_48_3 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue405_48_4 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -38016938747337742438251181279488000 := by
  decide +kernel

theorem shardValue405_48_5 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -85171890765571052949109562324889600 := by
  decide +kernel

theorem shardValue405_48_6 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -41062943170969598462453581201459200 := by
  decide +kernel

theorem shardValue405_48_7 : orbitGramRoots 25 host405 3
    (taggedRepresentatives tags405_48_7 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
