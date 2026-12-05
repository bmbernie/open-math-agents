import Erdos23Certificate90H8CoreHost187Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags187_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[1, 0, 7]), (3,[2, 0, 4])]
def tags187_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[2, 0, 6]), (3,[5, 1, 2]), (3,[3, 1, 4]), (3,[1, 3, 5])]
def tags187_48_2 : List (RootTag 8) := [(3,[3, 1, 6]), (3,[1, 3, 7]), (3,[1, 5, 7]), (3,[4, 2, 3]), (3,[6, 2, 3])]
def tags187_48_3 : List (RootTag 8) := [(3,[2, 4, 5]), (3,[2, 4, 6]), (3,[2, 5, 6]), (3,[3, 4, 6])]
def shards187_48 : List (List (RootTag 8)) := [tags187_48_0, tags187_48_1, tags187_48_2, tags187_48_3]
theorem shardsOK187_48 : taggedRepresentatives tags187_3 0x3 =
    taggedRepresentatives shards187_48.flatten 0x3 := by decide +kernel

theorem shardValue187_48_0 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -33371317054648439909643822297753600 := by
  decide +kernel

theorem shardValue187_48_1 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -26428831760270818213214781029990400 := by
  decide +kernel

theorem shardValue187_48_2 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -30640817548956850304698027755417600 := by
  decide +kernel

theorem shardValue187_48_3 : orbitGramRoots 25 host187 3
    (taggedRepresentatives tags187_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -25881642875508673565394735632179200 := by
  decide +kernel

end Erdos23Certificate90H8Core
