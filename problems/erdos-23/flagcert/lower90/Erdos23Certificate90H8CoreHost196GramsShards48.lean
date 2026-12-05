import Erdos23Certificate90H8CoreHost196Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags196_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[1, 0, 7])]
def tags196_48_1 : List (RootTag 8) := [(3,[2, 0, 4]), (3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 5]), (3,[6, 0, 7])]
def tags196_48_2 : List (RootTag 8) := [(3,[5, 1, 2]), (3,[3, 1, 4]), (3,[1, 3, 5]), (3,[1, 3, 7]), (3,[5, 1, 6])]
def tags196_48_3 : List (RootTag 8) := [(3,[1, 5, 7]), (3,[7, 1, 6]), (3,[4, 2, 3]), (3,[2, 4, 5]), (3,[5, 2, 6])]
def tags196_48_4 : List (RootTag 8) := [(3,[6, 5, 7])]
def shards196_48 : List (List (RootTag 8)) := [tags196_48_0, tags196_48_1, tags196_48_2, tags196_48_3, tags196_48_4]
theorem shardsOK196_48 : taggedRepresentatives tags196_3 0x3 =
    taggedRepresentatives shards196_48.flatten 0x3 := by decide +kernel

theorem shardValue196_48_0 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 11098382598063767758839254150860800 := by
  decide +kernel

theorem shardValue196_48_1 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 16364565667029932266099586323507200 := by
  decide +kernel

theorem shardValue196_48_2 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 10769364720354407486408602713446400 := by
  decide +kernel

theorem shardValue196_48_3 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3117281284028837824408006269696000 := by
  decide +kernel

theorem shardValue196_48_4 : orbitGramRoots 25 host196 3
    (taggedRepresentatives tags196_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -2028703091824746201002588484249600 := by
  decide +kernel

end Erdos23Certificate90H8Core
