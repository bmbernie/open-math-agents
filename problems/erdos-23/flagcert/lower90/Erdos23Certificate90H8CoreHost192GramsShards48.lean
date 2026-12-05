import Erdos23Certificate90H8CoreHost192Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags192_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[1, 0, 7])]
def tags192_48_1 : List (RootTag 8) := [(3,[2, 0, 4]), (3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 5]), (3,[5, 1, 2])]
def tags192_48_2 : List (RootTag 8) := [(3,[3, 1, 4]), (3,[1, 3, 5]), (3,[1, 3, 7]), (3,[5, 1, 6]), (3,[1, 5, 7])]
def tags192_48_3 : List (RootTag 8) := [(3,[4, 2, 3]), (3,[2, 4, 5]), (3,[5, 2, 6])]
def shards192_48 : List (List (RootTag 8)) := [tags192_48_0, tags192_48_1, tags192_48_2, tags192_48_3]
theorem shardsOK192_48 : taggedRepresentatives tags192_3 0x3 =
    taggedRepresentatives shards192_48.flatten 0x3 := by decide +kernel

theorem shardValue192_48_0 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -8258917809706329757161041377228800 := by
  decide +kernel

theorem shardValue192_48_1 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 1024161057503287911273137950771200 := by
  decide +kernel

theorem shardValue192_48_2 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -15336507155465882183192558953574400 := by
  decide +kernel

theorem shardValue192_48_3 : orbitGramRoots 25 host192 3
    (taggedRepresentatives tags192_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -32389260274577091372018331690598400 := by
  decide +kernel

end Erdos23Certificate90H8Core
