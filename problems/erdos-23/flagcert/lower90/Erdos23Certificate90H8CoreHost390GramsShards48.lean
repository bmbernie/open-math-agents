import Erdos23Certificate90H8CoreHost390Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags390_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags390_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6]), (3,[5, 0, 3])]
def tags390_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[0, 5, 6]), (3,[6, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags390_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 7]), (3,[4, 1, 5]), (3,[2, 3, 4])]
def tags390_48_4 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[3, 2, 7]), (3,[4, 2, 5]), (3,[5, 3, 4]), (3,[3, 5, 7])]
def tags390_48_5 : List (RootTag 8) := [(3,[7, 3, 6])]
def shards390_48 : List (List (RootTag 8)) := [tags390_48_0, tags390_48_1, tags390_48_2, tags390_48_3, tags390_48_4, tags390_48_5]
theorem shardsOK390_48 : taggedRepresentatives tags390_3 0x3 =
    taggedRepresentatives shards390_48.flatten 0x3 := by decide +kernel

theorem shardValue390_48_0 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -61055597661004291501535918199091200 := by
  decide +kernel

theorem shardValue390_48_1 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -126239692262095847755382791338086400 := by
  decide +kernel

theorem shardValue390_48_2 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 10801524484666319304098614977792000 := by
  decide +kernel

theorem shardValue390_48_3 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 9369544986787663358878538134886400 := by
  decide +kernel

theorem shardValue390_48_4 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 3015945833474130898054326684825600 := by
  decide +kernel

theorem shardValue390_48_5 : orbitGramRoots 25 host390 3
    (taggedRepresentatives tags390_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 6673027544579054551787660037888000 := by
  decide +kernel

end Erdos23Certificate90H8Core
