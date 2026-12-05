import Erdos23Certificate90H8CoreHost042Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags42_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags42_53_1 : List (RootTag 8) := [(0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 7]), (0,[1, 4, 7]), (0,[2, 3, 4])]
def tags42_53_2 : List (RootTag 8) := [(0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5]), (0,[2, 4, 6])]
def tags42_53_3 : List (RootTag 8) := [(0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5])]
def tags42_53_4 : List (RootTag 8) := [(0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7])]
def tags42_53_5 : List (RootTag 8) := [(0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards42_53 : List (List (RootTag 8)) := [tags42_53_0, tags42_53_1, tags42_53_2, tags42_53_3, tags42_53_4, tags42_53_5]
theorem shardsOK42_53 : taggedRepresentatives tags42_3 0x0 =
    taggedRepresentatives shards42_53.flatten 0x0 := by decide +kernel

theorem shardValue42_53_0 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -71618660657641884799031099705856000 := by
  decide +kernel

theorem shardValue42_53_1 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -73404351974545614141471901475942400 := by
  decide +kernel

theorem shardValue42_53_2 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -38635047758984356877349618173030400 := by
  decide +kernel

theorem shardValue42_53_3 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -35293168099943616115745120440627200 := by
  decide +kernel

theorem shardValue42_53_4 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -35293168099943616115745120440627200 := by
  decide +kernel

theorem shardValue42_53_5 : orbitGramRoots 25 host42 3
    (taggedRepresentatives tags42_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -63839573670432549371581142396006400 := by
  decide +kernel

end Erdos23Certificate90H8Core
