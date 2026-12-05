import Erdos23Certificate90H8CoreHost394Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags394_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags394_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags394_48_2 : List (RootTag 8) := [(3,[2, 0, 7]), (3,[5, 0, 3]), (3,[5, 0, 4]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags394_48_3 : List (RootTag 8) := [(3,[6, 1, 2]), (3,[7, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6])]
def tags394_48_4 : List (RootTag 8) := [(3,[1, 3, 7]), (3,[4, 1, 5]), (3,[1, 4, 6]), (3,[1, 4, 7]), (3,[1, 6, 7])]
def tags394_48_5 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[2, 3, 7]), (3,[4, 2, 5])]
def tags394_48_6 : List (RootTag 8) := [(3,[2, 4, 6]), (3,[2, 4, 7]), (3,[2, 6, 7]), (3,[5, 3, 4])]
def shards394_48 : List (List (RootTag 8)) := [tags394_48_0, tags394_48_1, tags394_48_2, tags394_48_3, tags394_48_4, tags394_48_5, tags394_48_6]
theorem shardsOK394_48 : taggedRepresentatives tags394_3 0x3 =
    taggedRepresentatives shards394_48.flatten 0x3 := by decide +kernel

theorem shardValue394_48_0 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 60529791642885070215146721407692800 := by
  decide +kernel

theorem shardValue394_48_1 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 58138829365451514427651830935500800 := by
  decide +kernel

theorem shardValue394_48_2 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -2390962277433555787494890472192000 := by
  decide +kernel

theorem shardValue394_48_3 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 60529791642885070215146721407692800 := by
  decide +kernel

theorem shardValue394_48_4 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 55747867088017958640156940463308800 := by
  decide +kernel

theorem shardValue394_48_5 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 121059583285770140430293442815385600 := by
  decide +kernel

theorem shardValue394_48_6 : orbitGramRoots 25 host394 3
    (taggedRepresentatives tags394_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -4781924554867111574989780944384000 := by
  decide +kernel

end Erdos23Certificate90H8Core
