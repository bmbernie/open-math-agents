import Erdos23Certificate90H8CoreHost389Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags389_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags389_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags389_48_2 : List (RootTag 8) := [(3,[5, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 6]), (3,[6, 0, 7]), (3,[3, 1, 2])]
def tags389_48_3 : List (RootTag 8) := [(3,[4, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 7]), (3,[4, 1, 5])]
def tags389_48_4 : List (RootTag 8) := [(3,[1, 4, 7]), (3,[7, 1, 6]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[4, 2, 5])]
def tags389_48_5 : List (RootTag 8) := [(3,[5, 3, 4])]
def shards389_48 : List (List (RootTag 8)) := [tags389_48_0, tags389_48_1, tags389_48_2, tags389_48_3, tags389_48_4, tags389_48_5]
theorem shardsOK389_48 : taggedRepresentatives tags389_3 0x3 =
    taggedRepresentatives shards389_48.flatten 0x3 := by decide +kernel

theorem shardValue389_48_0 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -38016938747337742438251181279488000 := by
  decide +kernel

theorem shardValue389_48_1 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -36857064671906529491367193793433600 := by
  decide +kernel

theorem shardValue389_48_2 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 48792571063151725101376924164864000 := by
  decide +kernel

theorem shardValue389_48_3 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 12492930969395323601856370524979200 := by
  decide +kernel

theorem shardValue389_48_4 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 33069426923050529281674174579916800 := by
  decide +kernel

theorem shardValue389_48_5 : orbitGramRoots 25 host389 3
    (taggedRepresentatives tags389_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
