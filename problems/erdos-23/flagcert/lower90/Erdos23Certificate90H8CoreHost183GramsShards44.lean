import Erdos23Certificate90H8CoreHost183Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags183_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags183_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags183_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[3, 4]), (1,[3, 6])]
def tags183_44_3 : List (RootTag 8) := [(1,[4, 7]), (1,[5, 7]), (1,[6, 7])]
def shards183_44 : List (List (RootTag 8)) := [tags183_44_0, tags183_44_1, tags183_44_2, tags183_44_3]
theorem shardsOK183_44 : taggedRepresentatives tags183_2 0x1 =
    taggedRepresentatives shards183_44.flatten 0x1 := by decide +kernel

theorem shardValue183_44_0 : orbitGramRoots 25 host183 2
    (taggedRepresentatives tags183_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 33032466615250424710577680249651200 := by
  decide +kernel

theorem shardValue183_44_1 : orbitGramRoots 25 host183 2
    (taggedRepresentatives tags183_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 33247384826612072990561065392537600 := by
  decide +kernel

theorem shardValue183_44_2 : orbitGramRoots 25 host183 2
    (taggedRepresentatives tags183_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 32817548403888776430594295106764800 := by
  decide +kernel

theorem shardValue183_44_3 : orbitGramRoots 25 host183 2
    (taggedRepresentatives tags183_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 33032466615250424710577680249651200 := by
  decide +kernel

end Erdos23Certificate90H8Core
