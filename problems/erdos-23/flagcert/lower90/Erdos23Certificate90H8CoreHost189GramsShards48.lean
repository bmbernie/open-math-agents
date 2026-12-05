import Erdos23Certificate90H8CoreHost189Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags189_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 7]), (3,[2, 0, 4])]
def tags189_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[2, 0, 6]), (3,[0, 2, 7]), (3,[7, 0, 5]), (3,[5, 1, 2])]
def tags189_48_2 : List (RootTag 8) := [(3,[3, 1, 4]), (3,[1, 3, 5]), (3,[3, 1, 6]), (3,[5, 1, 7]), (3,[4, 2, 3])]
def tags189_48_3 : List (RootTag 8) := [(3,[6, 2, 3]), (3,[2, 4, 5]), (3,[2, 4, 6]), (3,[2, 5, 6]), (3,[5, 2, 7])]
def tags189_48_4 : List (RootTag 8) := [(3,[3, 4, 6])]
def shards189_48 : List (List (RootTag 8)) := [tags189_48_0, tags189_48_1, tags189_48_2, tags189_48_3, tags189_48_4]
theorem shardsOK189_48 : taggedRepresentatives tags189_3 0x3 =
    taggedRepresentatives shards189_48.flatten 0x3 := by decide +kernel

theorem shardValue189_48_0 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 4383553297954031780881977729331200 := by
  decide +kernel

theorem shardValue189_48_1 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 920145729196957654674873631641600 := by
  decide +kernel

theorem shardValue189_48_2 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 35500689060719402958635499976396800 := by
  decide +kernel

theorem shardValue189_48_3 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 24324292798969655345485135304908800 := by
  decide +kernel

theorem shardValue189_48_4 : orbitGramRoots 25 host189 3
    (taggedRepresentatives tags189_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
