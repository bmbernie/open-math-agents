import Erdos23Certificate90H8CoreHost387Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags387_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags387_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6]), (3,[5, 0, 3])]
def tags387_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[0, 5, 6]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[1, 3, 4])]
def tags387_48_3 : List (RootTag 8) := [(3,[3, 1, 5]), (3,[3, 1, 7]), (3,[4, 1, 5]), (3,[2, 3, 4]), (3,[3, 2, 5])]
def tags387_48_4 : List (RootTag 8) := [(3,[3, 2, 7]), (3,[4, 2, 5]), (3,[5, 3, 4]), (3,[3, 5, 7])]
def shards387_48 : List (List (RootTag 8)) := [tags387_48_0, tags387_48_1, tags387_48_2, tags387_48_3, tags387_48_4]
theorem shardsOK387_48 : taggedRepresentatives tags387_3 0x3 =
    taggedRepresentatives shards387_48.flatten 0x3 := by decide +kernel

theorem shardValue387_48_0 : orbitGramRoots 25 host387 3
    (taggedRepresentatives tags387_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -43020862961732389646367002634240000 := by
  decide +kernel

theorem shardValue387_48_1 : orbitGramRoots 25 host387 3
    (taggedRepresentatives tags387_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -108204957562823945900213875773235200 := by
  decide +kernel

theorem shardValue387_48_2 : orbitGramRoots 25 host387 3
    (taggedRepresentatives tags387_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 22294685330360333180755743801600000 := by
  decide +kernel

theorem shardValue387_48_3 : orbitGramRoots 25 host387 3
    (taggedRepresentatives tags387_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 22163231639359166607479870504755200 := by
  decide +kernel

theorem shardValue387_48_4 : orbitGramRoots 25 host387 3
    (taggedRepresentatives tags387_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 44195009587717166641683867712665600 := by
  decide +kernel

end Erdos23Certificate90H8Core
