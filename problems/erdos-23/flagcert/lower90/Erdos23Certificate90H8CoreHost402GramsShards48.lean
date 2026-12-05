import Erdos23Certificate90H8CoreHost402Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags402_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags402_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6]), (3,[5, 0, 3])]
def tags402_48_2 : List (RootTag 8) := [(3,[6, 0, 3]), (3,[5, 0, 4]), (3,[6, 0, 4]), (3,[0, 5, 6]), (3,[3, 1, 2])]
def tags402_48_3 : List (RootTag 8) := [(3,[4, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 6]), (3,[4, 1, 5])]
def tags402_48_4 : List (RootTag 8) := [(3,[4, 1, 6]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[3, 2, 6]), (3,[4, 2, 5])]
def tags402_48_5 : List (RootTag 8) := [(3,[4, 2, 6]), (3,[5, 3, 4]), (3,[6, 3, 4]), (3,[3, 5, 6]), (3,[4, 5, 6])]
def shards402_48 : List (List (RootTag 8)) := [tags402_48_0, tags402_48_1, tags402_48_2, tags402_48_3, tags402_48_4, tags402_48_5]
theorem shardsOK402_48 : taggedRepresentatives tags402_3 0x3 =
    taggedRepresentatives shards402_48.flatten 0x3 := by decide +kernel

theorem shardValue402_48_0 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue402_48_1 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue402_48_2 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue402_48_3 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue402_48_4 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue402_48_5 : orbitGramRoots 25 host402 3
    (taggedRepresentatives tags402_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
