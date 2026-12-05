import Erdos23Certificate90H8CoreHost035Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags35_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[0, 1, 3]), (3,[0, 1, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags35_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[0, 2, 3]), (3,[0, 2, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags35_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[0, 3, 4]), (3,[0, 3, 5]), (3,[0, 3, 6]), (3,[0, 3, 7])]
def tags35_48_3 : List (RootTag 8) := [(3,[0, 4, 5]), (3,[0, 4, 6]), (3,[0, 4, 7]), (3,[0, 5, 6]), (3,[0, 5, 7])]
def tags35_48_4 : List (RootTag 8) := [(3,[0, 6, 7])]
def shards35_48 : List (List (RootTag 8)) := [tags35_48_0, tags35_48_1, tags35_48_2, tags35_48_3, tags35_48_4]
theorem shardsOK35_48 : taggedRepresentatives tags35_3 0x3 =
    taggedRepresentatives shards35_48.flatten 0x3 := by decide +kernel

theorem shardValue35_48_0 : orbitGramRoots 25 host35 3
    (taggedRepresentatives tags35_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue35_48_1 : orbitGramRoots 25 host35 3
    (taggedRepresentatives tags35_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue35_48_2 : orbitGramRoots 25 host35 3
    (taggedRepresentatives tags35_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue35_48_3 : orbitGramRoots 25 host35 3
    (taggedRepresentatives tags35_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue35_48_4 : orbitGramRoots 25 host35 3
    (taggedRepresentatives tags35_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
