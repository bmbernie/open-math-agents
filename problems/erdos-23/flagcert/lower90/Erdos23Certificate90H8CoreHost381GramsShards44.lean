import Erdos23Certificate90H8CoreHost381Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags381_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags381_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 4])]
def tags381_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[3, 5])]
def tags381_44_3 : List (RootTag 8) := [(1,[4, 6]), (1,[5, 6]), (1,[6, 7])]
def shards381_44 : List (List (RootTag 8)) := [tags381_44_0, tags381_44_1, tags381_44_2, tags381_44_3]
theorem shardsOK381_44 : taggedRepresentatives tags381_2 0x1 =
    taggedRepresentatives shards381_44.flatten 0x1 := by decide +kernel

theorem shardValue381_44_0 : orbitGramRoots 25 host381 2
    (taggedRepresentatives tags381_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6368935134335094035546521323110400 := by
  decide +kernel

theorem shardValue381_44_1 : orbitGramRoots 25 host381 2
    (taggedRepresentatives tags381_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18908511890481140042811052553011200 := by
  decide +kernel

theorem shardValue381_44_2 : orbitGramRoots 25 host381 2
    (taggedRepresentatives tags381_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 32535740170513692166058052172185600 := by
  decide +kernel

theorem shardValue381_44_3 : orbitGramRoots 25 host381 2
    (taggedRepresentatives tags381_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18512531354769276596334020901273600 := by
  decide +kernel

end Erdos23Certificate90H8Core
