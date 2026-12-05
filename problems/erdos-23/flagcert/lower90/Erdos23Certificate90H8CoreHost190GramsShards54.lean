import Erdos23Certificate90H8CoreHost190Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags190_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags190_54_1 : List (RootTag 8) := [(1,[0, 6, 3]), (1,[0, 6, 4]), (1,[0, 6, 7]), (1,[1, 3, 2]), (1,[2, 4, 1])]
def tags190_54_2 : List (RootTag 8) := [(1,[1, 3, 6]), (1,[1, 3, 7]), (1,[1, 5, 4]), (1,[1, 5, 7]), (1,[2, 5, 3])]
def tags190_54_3 : List (RootTag 8) := [(1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[3, 4, 5]), (1,[3, 4, 6])]
def tags190_54_4 : List (RootTag 8) := [(1,[3, 4, 7]), (1,[5, 6, 3]), (1,[5, 6, 4]), (1,[5, 6, 7])]
def shards190_54 : List (List (RootTag 8)) := [tags190_54_0, tags190_54_1, tags190_54_2, tags190_54_3, tags190_54_4]
theorem shardsOK190_54 : taggedRepresentatives tags190_3 0x1 =
    taggedRepresentatives shards190_54.flatten 0x1 := by decide +kernel

theorem shardValue190_54_0 : orbitGramRoots 25 host190 3
    (taggedRepresentatives tags190_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 189723188580216150315313361697177600 := by
  decide +kernel

theorem shardValue190_54_1 : orbitGramRoots 25 host190 3
    (taggedRepresentatives tags190_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 26168546299944592646991457306214400 := by
  decide +kernel

theorem shardValue190_54_2 : orbitGramRoots 25 host190 3
    (taggedRepresentatives tags190_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 145276811047263307532383433628057600 := by
  decide +kernel

theorem shardValue190_54_3 : orbitGramRoots 25 host190 3
    (taggedRepresentatives tags190_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 3790459290388565924535547124121600 := by
  decide +kernel

theorem shardValue190_54_4 : orbitGramRoots 25 host190 3
    (taggedRepresentatives tags190_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 83601249062827868496203138570649600 := by
  decide +kernel

end Erdos23Certificate90H8Core
