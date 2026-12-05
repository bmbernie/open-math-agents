import Erdos23Certificate90H8CoreHost188Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags188_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[2, 0, 4]), (3,[2, 0, 5])]
def tags188_48_1 : List (RootTag 8) := [(3,[2, 0, 6]), (3,[2, 0, 7]), (3,[5, 1, 2]), (3,[3, 1, 4]), (3,[1, 3, 5])]
def tags188_48_2 : List (RootTag 8) := [(3,[3, 1, 6]), (3,[4, 2, 3]), (3,[6, 2, 3]), (3,[2, 4, 5]), (3,[2, 4, 6])]
def tags188_48_3 : List (RootTag 8) := [(3,[2, 4, 7]), (3,[2, 5, 6]), (3,[2, 5, 7]), (3,[2, 6, 7]), (3,[3, 4, 6])]
def shards188_48 : List (List (RootTag 8)) := [tags188_48_0, tags188_48_1, tags188_48_2, tags188_48_3]
theorem shardsOK188_48 : taggedRepresentatives tags188_3 0x3 =
    taggedRepresentatives shards188_48.flatten 0x3 := by decide +kernel

theorem shardValue188_48_0 : orbitGramRoots 25 host188 3
    (taggedRepresentatives tags188_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -9888880907833269510916209830860800 := by
  decide +kernel

theorem shardValue188_48_1 : orbitGramRoots 25 host188 3
    (taggedRepresentatives tags188_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -8644390462868397996008921294131200 := by
  decide +kernel

theorem shardValue188_48_2 : orbitGramRoots 25 host188 3
    (taggedRepresentatives tags188_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -6194212197390990844592447646720000 := by
  decide +kernel

theorem shardValue188_48_3 : orbitGramRoots 25 host188 3
    (taggedRepresentatives tags188_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -13050301977077763690561189102336000 := by
  decide +kernel

end Erdos23Certificate90H8Core
