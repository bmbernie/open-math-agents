import Erdos23Certificate90H8CoreHost047Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags47_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags47_53_1 : List (RootTag 8) := [(0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 6]), (0,[1, 4, 6]), (0,[1, 4, 7])]
def tags47_53_2 : List (RootTag 8) := [(0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 4, 5]), (0,[2, 4, 7])]
def tags47_53_3 : List (RootTag 8) := [(0,[2, 5, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 5, 6]), (0,[4, 5, 6])]
def tags47_53_4 : List (RootTag 8) := [(0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards47_53 : List (List (RootTag 8)) := [tags47_53_0, tags47_53_1, tags47_53_2, tags47_53_3, tags47_53_4]
theorem shardsOK47_53 : taggedRepresentatives tags47_3 0x0 =
    taggedRepresentatives shards47_53.flatten 0x0 := by decide +kernel

theorem shardValue47_53_0 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 57633228331093886525351331684249600 := by
  decide +kernel

theorem shardValue47_53_1 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -44582036929559943569798607184435200 := by
  decide +kernel

theorem shardValue47_53_2 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -67013175141411586301074152644352000 := by
  decide +kernel

theorem shardValue47_53_3 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -52530192778321037042792790076569600 := by
  decide +kernel

theorem shardValue47_53_4 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 8550047222715829958216245129881600 := by
  decide +kernel

end Erdos23Certificate90H8Core
