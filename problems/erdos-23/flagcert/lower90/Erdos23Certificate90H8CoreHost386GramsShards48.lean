import Erdos23Certificate90H8CoreHost386Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags386_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags386_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags386_48_2 : List (RootTag 8) := [(3,[5, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 6]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags386_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 7]), (3,[4, 1, 5]), (3,[1, 4, 7])]
def tags386_48_4 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[4, 2, 5]), (3,[5, 3, 4])]
def shards386_48 : List (List (RootTag 8)) := [tags386_48_0, tags386_48_1, tags386_48_2, tags386_48_3, tags386_48_4]
theorem shardsOK386_48 : taggedRepresentatives tags386_3 0x3 =
    taggedRepresentatives shards386_48.flatten 0x3 := by decide +kernel

theorem shardValue386_48_0 : orbitGramRoots 25 host386 3
    (taggedRepresentatives tags386_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 24319868874461144053723700163532800 := by
  decide +kernel

theorem shardValue386_48_1 : orbitGramRoots 25 host386 3
    (taggedRepresentatives tags386_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 55139621508852422637371073522278400 := by
  decide +kernel

theorem shardValue386_48_2 : orbitGramRoots 25 host386 3
    (taggedRepresentatives tags386_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 40509845652359571957019432062720000 := by
  decide +kernel

theorem shardValue386_48_3 : orbitGramRoots 25 host386 3
    (taggedRepresentatives tags386_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 80230969158712144474383624344371200 := by
  decide +kernel

theorem shardValue386_48_4 : orbitGramRoots 25 host386 3
    (taggedRepresentatives tags386_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
