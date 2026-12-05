import Erdos23Certificate90H8CoreHost193Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags193_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[2, 0, 4])]
def tags193_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 5]), (3,[5, 1, 2]), (3,[3, 1, 4])]
def tags193_48_2 : List (RootTag 8) := [(3,[1, 3, 5]), (3,[3, 1, 7]), (3,[5, 1, 6]), (3,[4, 2, 3]), (3,[2, 4, 5])]
def tags193_48_3 : List (RootTag 8) := [(3,[5, 2, 6]), (3,[3, 4, 7])]
def shards193_48 : List (List (RootTag 8)) := [tags193_48_0, tags193_48_1, tags193_48_2, tags193_48_3]
theorem shardsOK193_48 : taggedRepresentatives tags193_3 0x3 =
    taggedRepresentatives shards193_48.flatten 0x3 := by decide +kernel

theorem shardValue193_48_0 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 35279632442349963904815725926348800 := by
  decide +kernel

theorem shardValue193_48_1 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 18555123242531916086126982293145600 := by
  decide +kernel

theorem shardValue193_48_2 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 16739365873105348408823649082675200 := by
  decide +kernel

theorem shardValue193_48_3 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -1857448787983328251770425863372800 := by
  decide +kernel

end Erdos23Certificate90H8Core
