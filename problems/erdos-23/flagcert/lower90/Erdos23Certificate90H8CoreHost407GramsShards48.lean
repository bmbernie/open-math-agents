import Erdos23Certificate90H8CoreHost407Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags407_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags407_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags407_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[6, 0, 3]), (3,[7, 0, 3]), (3,[5, 0, 4])]
def tags407_48_3 : List (RootTag 8) := [(3,[6, 0, 4]), (3,[7, 0, 4]), (3,[0, 5, 6]), (3,[0, 5, 7]), (3,[0, 6, 7])]
def tags407_48_4 : List (RootTag 8) := [(3,[3, 1, 2]), (3,[4, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 6])]
def tags407_48_5 : List (RootTag 8) := [(3,[3, 1, 7]), (3,[4, 1, 5]), (3,[4, 1, 6]), (3,[4, 1, 7]), (3,[2, 3, 4])]
def tags407_48_6 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[3, 2, 6]), (3,[3, 2, 7]), (3,[4, 2, 5]), (3,[4, 2, 6])]
def tags407_48_7 : List (RootTag 8) := [(3,[4, 2, 7]), (3,[5, 3, 4]), (3,[6, 3, 4]), (3,[7, 3, 4]), (3,[3, 5, 6])]
def tags407_48_8 : List (RootTag 8) := [(3,[3, 5, 7]), (3,[3, 6, 7]), (3,[4, 5, 6]), (3,[4, 5, 7]), (3,[4, 6, 7])]
def shards407_48 : List (List (RootTag 8)) := [tags407_48_0, tags407_48_1, tags407_48_2, tags407_48_3, tags407_48_4, tags407_48_5, tags407_48_6, tags407_48_7, tags407_48_8]
theorem shardsOK407_48 : taggedRepresentatives tags407_3 0x3 =
    taggedRepresentatives shards407_48.flatten 0x3 := by decide +kernel

theorem shardValue407_48_0 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_1 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_2 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_3 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_4 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_5 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_6 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_7 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_7 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue407_48_8 : orbitGramRoots 25 host407 3
    (taggedRepresentatives tags407_48_8 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
