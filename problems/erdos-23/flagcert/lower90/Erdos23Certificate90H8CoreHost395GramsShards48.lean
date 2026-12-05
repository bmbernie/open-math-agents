import Erdos23Certificate90H8CoreHost395Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags395_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags395_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags395_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[7, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 7])]
def tags395_48_3 : List (RootTag 8) := [(3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5])]
def tags395_48_4 : List (RootTag 8) := [(3,[1, 3, 6]), (3,[3, 1, 7]), (3,[4, 1, 5]), (3,[1, 4, 6]), (3,[2, 3, 4])]
def tags395_48_5 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[2, 3, 6]), (3,[3, 2, 7]), (3,[4, 2, 5]), (3,[2, 4, 6])]
def tags395_48_6 : List (RootTag 8) := [(3,[5, 3, 4]), (3,[3, 5, 7])]
def shards395_48 : List (List (RootTag 8)) := [tags395_48_0, tags395_48_1, tags395_48_2, tags395_48_3, tags395_48_4, tags395_48_5, tags395_48_6]
theorem shardsOK395_48 : taggedRepresentatives tags395_3 0x3 =
    taggedRepresentatives shards395_48.flatten 0x3 := by decide +kernel

theorem shardValue395_48_0 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -38338417747234611555753099542169600 := by
  decide +kernel

theorem shardValue395_48_1 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -79722839918101079135708599006310400 := by
  decide +kernel

theorem shardValue395_48_2 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -44483605199877974319858268486656000 := by
  decide +kernel

theorem shardValue395_48_3 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 3046004423631856024202399921971200 := by
  decide +kernel

theorem shardValue395_48_4 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -84345025158928513887712567989811200 := by
  decide +kernel

theorem shardValue395_48_5 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -84345025158928513887712567989811200 := by
  decide +kernel

theorem shardValue395_48_6 : orbitGramRoots 25 host395 3
    (taggedRepresentatives tags395_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3099183029011506739902769022515200 := by
  decide +kernel

end Erdos23Certificate90H8Core
