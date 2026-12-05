import Erdos23Certificate90H8CoreHost401Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags401_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags401_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6]), (3,[5, 0, 3])]
def tags401_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[5, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2])]
def tags401_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6]), (3,[4, 1, 5]), (3,[1, 4, 6])]
def tags401_48_4 : List (RootTag 8) := [(3,[6, 1, 7]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5])]
def tags401_48_5 : List (RootTag 8) := [(3,[2, 4, 6]), (3,[6, 2, 7]), (3,[5, 3, 4]), (3,[5, 3, 7]), (3,[5, 4, 7])]
def tags401_48_6 : List (RootTag 8) := [(3,[7, 5, 6])]
def shards401_48 : List (List (RootTag 8)) := [tags401_48_0, tags401_48_1, tags401_48_2, tags401_48_3, tags401_48_4, tags401_48_5, tags401_48_6]
theorem shardsOK401_48 : taggedRepresentatives tags401_3 0x3 =
    taggedRepresentatives shards401_48.flatten 0x3 := by decide +kernel

theorem shardValue401_48_0 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -25552582481645882406320309081395200 := by
  decide +kernel

theorem shardValue401_48_1 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -25552582481645882406320309081395200 := by
  decide +kernel

theorem shardValue401_48_2 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -1112551106613133854256628255078400 := by
  decide +kernel

theorem shardValue401_48_3 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -51105164963291764812640618162790400 := by
  decide +kernel

theorem shardValue401_48_4 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -87962310462519189815087437864704000 := by
  decide +kernel

theorem shardValue401_48_5 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 24726867012227338664653199937484800 := by
  decide +kernel

theorem shardValue401_48_6 : orbitGramRoots 25 host401 3
    (taggedRepresentatives tags401_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -9789977837421497235851895391027200 := by
  decide +kernel

end Erdos23Certificate90H8Core
