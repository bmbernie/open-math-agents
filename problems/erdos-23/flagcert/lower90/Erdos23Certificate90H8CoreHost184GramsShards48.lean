import Erdos23Certificate90H8CoreHost184Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags184_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[0, 1, 4]), (3,[1, 0, 5]), (3,[2, 0, 3])]
def tags184_48_1 : List (RootTag 8) := [(3,[0, 2, 4]), (3,[2, 0, 6]), (3,[4, 0, 5]), (3,[4, 0, 6]), (3,[3, 1, 2])]
def tags184_48_2 : List (RootTag 8) := [(3,[1, 3, 5]), (3,[3, 1, 7]), (3,[5, 1, 4]), (3,[5, 1, 7]), (3,[2, 3, 6])]
def tags184_48_3 : List (RootTag 8) := [(3,[3, 2, 7]), (3,[6, 2, 4]), (3,[6, 2, 7]), (3,[7, 3, 5]), (3,[7, 3, 6])]
def tags184_48_4 : List (RootTag 8) := [(3,[4, 5, 6]), (3,[5, 4, 7]), (3,[6, 4, 7]), (3,[7, 5, 6])]
def shards184_48 : List (List (RootTag 8)) := [tags184_48_0, tags184_48_1, tags184_48_2, tags184_48_3, tags184_48_4]
theorem shardsOK184_48 : taggedRepresentatives tags184_3 0x3 =
    taggedRepresentatives shards184_48.flatten 0x3 := by decide +kernel

theorem shardValue184_48_0 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 52169566409467995552047038218240000 := by
  decide +kernel

theorem shardValue184_48_1 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 52169566409467995552047038218240000 := by
  decide +kernel

theorem shardValue184_48_2 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 52169566409467995552047038218240000 := by
  decide +kernel

theorem shardValue184_48_3 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 52169566409467995552047038218240000 := by
  decide +kernel

theorem shardValue184_48_4 : orbitGramRoots 25 host184 3
    (taggedRepresentatives tags184_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 41735653127574396441637630574592000 := by
  decide +kernel

end Erdos23Certificate90H8Core
