import Erdos23Certificate90H8CoreHost044Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags44_54_0 : List (RootTag 8) := [(1,[0, 1, 7]), (1,[0, 2, 5]), (1,[0, 2, 6]), (1,[0, 3, 5]), (1,[0, 3, 6])]
def tags44_54_1 : List (RootTag 8) := [(1,[0, 3, 7]), (1,[0, 4, 5]), (1,[0, 4, 6]), (1,[0, 4, 7]), (1,[1, 5, 2])]
def tags44_54_2 : List (RootTag 8) := [(1,[1, 6, 2]), (1,[2, 7, 1]), (1,[1, 5, 3]), (1,[1, 6, 3]), (1,[1, 5, 4])]
def tags44_54_3 : List (RootTag 8) := [(1,[1, 6, 4]), (1,[1, 5, 7]), (1,[1, 6, 7]), (1,[2, 7, 3]), (1,[2, 7, 4])]
def tags44_54_4 : List (RootTag 8) := [(1,[2, 7, 5]), (1,[2, 7, 6])]
def shards44_54 : List (List (RootTag 8)) := [tags44_54_0, tags44_54_1, tags44_54_2, tags44_54_3, tags44_54_4]
theorem shardsOK44_54 : taggedRepresentatives tags44_3 0x1 =
    taggedRepresentatives shards44_54.flatten 0x1 := by decide +kernel

theorem shardValue44_54_0 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = -276552704185376611089395915882496000 := by
  decide +kernel

theorem shardValue44_54_1 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -87499486052300471614247391023923200 := by
  decide +kernel

theorem shardValue44_54_2 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -12070972186443384213574075215052800 := by
  decide +kernel

theorem shardValue44_54_3 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -14631851410723000006648885562572800 := by
  decide +kernel

theorem shardValue44_54_4 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -30904925388753793699297681116364800 := by
  decide +kernel

end Erdos23Certificate90H8Core
