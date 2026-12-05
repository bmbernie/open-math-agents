import Erdos23Certificate90H8CoreHost191Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags191_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[0, 1, 7])]
def tags191_48_1 : List (RootTag 8) := [(3,[2, 0, 4]), (3,[2, 0, 5]), (3,[0, 2, 6]), (3,[0, 2, 7]), (3,[6, 0, 5])]
def tags191_48_2 : List (RootTag 8) := [(3,[0, 6, 7]), (3,[5, 1, 2]), (3,[3, 1, 4]), (3,[1, 3, 5]), (3,[5, 1, 6])]
def tags191_48_3 : List (RootTag 8) := [(3,[4, 2, 3]), (3,[2, 4, 5]), (3,[5, 2, 6])]
def shards191_48 : List (List (RootTag 8)) := [tags191_48_0, tags191_48_1, tags191_48_2, tags191_48_3]
theorem shardsOK191_48 : taggedRepresentatives tags191_3 0x3 =
    taggedRepresentatives shards191_48.flatten 0x3 := by decide +kernel

theorem shardValue191_48_0 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 32764987064742781450880856411187200 := by
  decide +kernel

theorem shardValue191_48_1 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 6241406035578836272867280835532800 := by
  decide +kernel

theorem shardValue191_48_2 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 41142881622169179044277647134003200 := by
  decide +kernel

theorem shardValue191_48_3 : orbitGramRoots 25 host191 3
    (taggedRepresentatives tags191_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6091209767497651923834408121344000 := by
  decide +kernel

end Erdos23Certificate90H8Core
