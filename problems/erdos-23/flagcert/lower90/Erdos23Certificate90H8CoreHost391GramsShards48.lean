import Erdos23Certificate90H8CoreHost391Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags391_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags391_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6]), (3,[5, 0, 3])]
def tags391_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4])]
def tags391_48_3 : List (RootTag 8) := [(3,[3, 1, 5]), (3,[1, 3, 6]), (3,[4, 1, 5]), (3,[1, 4, 6]), (3,[2, 3, 4])]
def tags391_48_4 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6]), (3,[5, 3, 4])]
def shards391_48 : List (List (RootTag 8)) := [tags391_48_0, tags391_48_1, tags391_48_2, tags391_48_3, tags391_48_4]
theorem shardsOK391_48 : taggedRepresentatives tags391_3 0x3 =
    taggedRepresentatives shards391_48.flatten 0x3 := by decide +kernel

theorem shardValue391_48_0 : orbitGramRoots 25 host391 3
    (taggedRepresentatives tags391_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3099183029011506739902769022515200 := by
  decide +kernel

theorem shardValue391_48_1 : orbitGramRoots 25 host391 3
    (taggedRepresentatives tags391_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3099183029011506739902769022515200 := by
  decide +kernel

theorem shardValue391_48_2 : orbitGramRoots 25 host391 3
    (taggedRepresentatives tags391_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue391_48_3 : orbitGramRoots 25 host391 3
    (taggedRepresentatives tags391_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6198366058023013479805538045030400 := by
  decide +kernel

theorem shardValue391_48_4 : orbitGramRoots 25 host391 3
    (taggedRepresentatives tags391_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6198366058023013479805538045030400 := by
  decide +kernel

end Erdos23Certificate90H8Core
