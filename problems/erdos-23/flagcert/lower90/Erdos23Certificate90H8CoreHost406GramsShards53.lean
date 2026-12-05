import Erdos23Certificate90H8CoreHost406Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags406_53_0 : List (RootTag 8) := [(0,[0, 3, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 5, 6])]
def tags406_53_1 : List (RootTag 8) := [(0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7])]
def tags406_53_2 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards406_53 : List (List (RootTag 8)) := [tags406_53_0, tags406_53_1, tags406_53_2]
theorem shardsOK406_53 : taggedRepresentatives tags406_3 0x0 =
    taggedRepresentatives shards406_53.flatten 0x0 := by decide +kernel

theorem shardValue406_53_0 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -75909764820825031813899294734899200 := by
  decide +kernel

theorem shardValue406_53_1 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 94372940960275072813147970110771200 := by
  decide +kernel

theorem shardValue406_53_2 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 24365889670625051673574678952908800 := by
  decide +kernel

end Erdos23Certificate90H8Core
