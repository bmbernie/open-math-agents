import Erdos23Certificate90H8CoreHost194Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags194_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[0, 1, 7])]
def tags194_48_1 : List (RootTag 8) := [(3,[2, 0, 4]), (3,[2, 0, 5]), (3,[0, 2, 6]), (3,[0, 2, 7]), (3,[6, 0, 5])]
def tags194_48_2 : List (RootTag 8) := [(3,[7, 0, 5]), (3,[0, 6, 7]), (3,[5, 1, 2]), (3,[3, 1, 4]), (3,[1, 3, 5])]
def tags194_48_3 : List (RootTag 8) := [(3,[5, 1, 6]), (3,[5, 1, 7]), (3,[4, 2, 3]), (3,[2, 4, 5]), (3,[5, 2, 6])]
def tags194_48_4 : List (RootTag 8) := [(3,[5, 2, 7]), (3,[5, 6, 7])]
def shards194_48 : List (List (RootTag 8)) := [tags194_48_0, tags194_48_1, tags194_48_2, tags194_48_3, tags194_48_4]
theorem shardsOK194_48 : taggedRepresentatives tags194_3 0x3 =
    taggedRepresentatives shards194_48.flatten 0x3 := by decide +kernel

theorem shardValue194_48_0 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 18241341839339020312448432921241600 := by
  decide +kernel

theorem shardValue194_48_1 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6877213808897204977412113749043200 := by
  decide +kernel

theorem shardValue194_48_2 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 37607910888988410521797117889740800 := by
  decide +kernel

theorem shardValue194_48_3 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 9602416732736741737778673036595200 := by
  decide +kernel

theorem shardValue194_48_4 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -962312836005147831385966060953600 := by
  decide +kernel

end Erdos23Certificate90H8Core
