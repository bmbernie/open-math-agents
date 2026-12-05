import Erdos23Certificate90H8CoreHost193Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags193_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags193_54_1 : List (RootTag 8) := [(1,[0, 6, 3]), (1,[3, 7, 0]), (1,[0, 6, 4]), (1,[0, 6, 7]), (1,[1, 3, 2])]
def tags193_54_2 : List (RootTag 8) := [(1,[2, 4, 1]), (1,[1, 3, 6]), (1,[1, 5, 4]), (1,[1, 5, 7]), (1,[2, 5, 3])]
def tags193_54_3 : List (RootTag 8) := [(1,[3, 7, 2]), (1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[3, 4, 5])]
def tags193_54_4 : List (RootTag 8) := [(1,[3, 4, 6]), (1,[5, 6, 3]), (1,[3, 7, 5]), (1,[3, 7, 6]), (1,[5, 6, 4])]
def tags193_54_5 : List (RootTag 8) := [(1,[5, 6, 7])]
def shards193_54 : List (List (RootTag 8)) := [tags193_54_0, tags193_54_1, tags193_54_2, tags193_54_3, tags193_54_4, tags193_54_5]
theorem shardsOK193_54 : taggedRepresentatives tags193_3 0x1 =
    taggedRepresentatives shards193_54.flatten 0x1 := by decide +kernel

theorem shardValue193_54_0 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 51780916079889068210665104919756800 := by
  decide +kernel

theorem shardValue193_54_1 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 52151661262901269599047056362700800 := by
  decide +kernel

theorem shardValue193_54_2 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 38213284066902092108579519648563200 := by
  decide +kernel

theorem shardValue193_54_3 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -7863536535212972156348196215193600 := by
  decide +kernel

theorem shardValue193_54_4 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -5600500190514732026007924985036800 := by
  decide +kernel

theorem shardValue193_54_5 : orbitGramRoots 25 host193 3
    (taggedRepresentatives tags193_54_5 0x1) (shortcutOrbit 128 autos54 coefficient54) = -36485767593146498877674193582489600 := by
  decide +kernel

end Erdos23Certificate90H8Core
