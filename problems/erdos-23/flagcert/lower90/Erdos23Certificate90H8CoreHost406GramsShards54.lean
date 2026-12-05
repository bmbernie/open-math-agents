import Erdos23Certificate90H8CoreHost406Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags406_54_0 : List (RootTag 8) := [(1,[0, 7, 4]), (1,[1, 4, 7]), (1,[2, 4, 7]), (1,[3, 7, 4]), (1,[4, 5, 7])]
def tags406_54_1 : List (RootTag 8) := [(1,[4, 6, 7])]
def shards406_54 : List (List (RootTag 8)) := [tags406_54_0, tags406_54_1]
theorem shardsOK406_54 : taggedRepresentatives tags406_3 0x1 =
    taggedRepresentatives shards406_54.flatten 0x1 := by decide +kernel

theorem shardValue406_54_0 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 113032791664298011398275691872256000 := by
  decide +kernel

theorem shardValue406_54_1 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 945308948524718710193164792627200 := by
  decide +kernel

end Erdos23Certificate90H8Core
