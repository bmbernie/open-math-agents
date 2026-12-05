import Erdos23Certificate90H8CoreHost388Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags388_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags388_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6]), (3,[5, 0, 3])]
def tags388_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[0, 5, 6]), (3,[6, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags388_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[4, 1, 5]), (3,[2, 3, 4]), (3,[3, 2, 5])]
def tags388_48_4 : List (RootTag 8) := [(3,[4, 2, 5]), (3,[5, 3, 4])]
def shards388_48 : List (List (RootTag 8)) := [tags388_48_0, tags388_48_1, tags388_48_2, tags388_48_3, tags388_48_4]
theorem shardsOK388_48 : taggedRepresentatives tags388_3 0x3 =
    taggedRepresentatives shards388_48.flatten 0x3 := by decide +kernel

theorem shardValue388_48_0 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 9369544986787663358878538134886400 := by
  decide +kernel

theorem shardValue388_48_1 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 14610593033488061965446121329868800 := by
  decide +kernel

theorem shardValue388_48_2 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 5899807931764200054335923703961600 := by
  decide +kernel

theorem shardValue388_48_3 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue388_48_4 : orbitGramRoots 25 host388 3
    (taggedRepresentatives tags388_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
