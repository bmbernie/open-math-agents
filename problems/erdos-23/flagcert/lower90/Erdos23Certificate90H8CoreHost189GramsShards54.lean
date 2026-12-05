import Erdos23Certificate90H8CoreHost189Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags189_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 6]), (1,[0, 2, 3]), (1,[3, 4, 0]), (1,[3, 6, 0])]
def tags189_54_1 : List (RootTag 8) := [(1,[0, 7, 3]), (1,[0, 7, 4]), (1,[0, 7, 6]), (1,[1, 3, 2]), (1,[2, 4, 1])]
def tags189_54_2 : List (RootTag 8) := [(1,[2, 6, 1]), (1,[1, 3, 7]), (1,[1, 5, 4]), (1,[1, 5, 6]), (1,[2, 5, 3])]
def tags189_54_3 : List (RootTag 8) := [(1,[2, 4, 7]), (1,[2, 6, 7]), (1,[3, 4, 5]), (1,[3, 4, 7]), (1,[3, 6, 5])]
def tags189_54_4 : List (RootTag 8) := [(1,[5, 7, 3]), (1,[3, 6, 7]), (1,[5, 7, 4]), (1,[5, 7, 6])]
def shards189_54 : List (List (RootTag 8)) := [tags189_54_0, tags189_54_1, tags189_54_2, tags189_54_3, tags189_54_4]
theorem shardsOK189_54 : taggedRepresentatives tags189_3 0x1 =
    taggedRepresentatives shards189_54.flatten 0x1 := by decide +kernel

theorem shardValue189_54_0 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 159669558986051765247829419737088000 := by
  decide +kernel

theorem shardValue189_54_1 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 96165875689802957329369896325939200 := by
  decide +kernel

theorem shardValue189_54_2 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 89808083661612983505537533416243200 := by
  decide +kernel

theorem shardValue189_54_3 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -33725100968605815507618174089625600 := by
  decide +kernel

theorem shardValue189_54_4 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 54377281090067055736264127048908800 := by
  decide +kernel

end Erdos23Certificate90H8Core
