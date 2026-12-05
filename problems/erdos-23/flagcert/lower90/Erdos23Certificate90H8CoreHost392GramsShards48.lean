import Erdos23Certificate90H8CoreHost392Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags392_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags392_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags392_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 7]), (3,[3, 1, 2])]
def tags392_48_3 : List (RootTag 8) := [(3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6])]
def tags392_48_4 : List (RootTag 8) := [(3,[4, 1, 5]), (3,[1, 4, 6]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6])]
def tags392_48_5 : List (RootTag 8) := [(3,[4, 2, 5]), (3,[2, 4, 6]), (3,[5, 3, 4])]
def shards392_48 : List (List (RootTag 8)) := [tags392_48_0, tags392_48_1, tags392_48_2, tags392_48_3, tags392_48_4, tags392_48_5]
theorem shardsOK392_48 : taggedRepresentatives tags392_3 0x3 =
    taggedRepresentatives shards392_48.flatten 0x3 := by decide +kernel

theorem shardValue392_48_0 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -32287919669642615027983625686579200 := by
  decide +kernel

theorem shardValue392_48_1 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -15522204250628232637978469060812800 := by
  decide +kernel

theorem shardValue392_48_2 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 57012653689371621200472842094796800 := by
  decide +kernel

theorem shardValue392_48_3 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3099183029011506739902769022515200 := by
  decide +kernel

theorem shardValue392_48_4 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6198366058023013479805538045030400 := by
  decide +kernel

theorem shardValue392_48_5 : orbitGramRoots 25 host392 3
    (taggedRepresentatives tags392_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3099183029011506739902769022515200 := by
  decide +kernel

end Erdos23Certificate90H8Core
