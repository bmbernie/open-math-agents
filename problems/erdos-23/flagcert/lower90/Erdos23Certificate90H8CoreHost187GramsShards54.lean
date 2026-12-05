import Erdos23Certificate90H8CoreHost187Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags187_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 6]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags187_54_1 : List (RootTag 8) := [(1,[3, 6, 0]), (1,[1, 3, 2]), (1,[2, 4, 1]), (1,[2, 6, 1]), (1,[1, 7, 2])]
def tags187_54_2 : List (RootTag 8) := [(1,[1, 5, 4]), (1,[1, 7, 4]), (1,[1, 5, 6]), (1,[1, 7, 6]), (1,[2, 5, 3])]
def tags187_54_3 : List (RootTag 8) := [(1,[2, 4, 7]), (1,[2, 5, 7]), (1,[2, 6, 7]), (1,[3, 4, 5]), (1,[3, 4, 7])]
def tags187_54_4 : List (RootTag 8) := [(1,[3, 6, 5]), (1,[3, 6, 7])]
def shards187_54 : List (List (RootTag 8)) := [tags187_54_0, tags187_54_1, tags187_54_2, tags187_54_3, tags187_54_4]
theorem shardsOK187_54 : taggedRepresentatives tags187_3 0x1 =
    taggedRepresentatives shards187_54.flatten 0x1 := by decide +kernel

theorem shardValue187_54_0 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 42026387000452593730916989059072000 := by
  decide +kernel

theorem shardValue187_54_1 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -401406575097377140715403291613593600 := by
  decide +kernel

theorem shardValue187_54_2 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -57171470198405627928657173874278400 := by
  decide +kernel

theorem shardValue187_54_3 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 5287408640423649525255224264294400 := by
  decide +kernel

theorem shardValue187_54_4 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 27073855251723658743713082625228800 := by
  decide +kernel

end Erdos23Certificate90H8Core
