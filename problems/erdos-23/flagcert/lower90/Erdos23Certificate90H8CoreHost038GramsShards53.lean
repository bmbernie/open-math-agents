import Erdos23Certificate90H8CoreHost038Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags38_53_0 : List (RootTag 8) := [(0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 3, 4])]
def tags38_53_1 : List (RootTag 8) := [(0,[1, 3, 5]), (0,[1, 4, 5]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6])]
def tags38_53_2 : List (RootTag 8) := [(0,[2, 3, 7]), (0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6])]
def tags38_53_3 : List (RootTag 8) := [(0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7])]
def tags38_53_4 : List (RootTag 8) := [(0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7])]
def tags38_53_5 : List (RootTag 8) := [(0,[4, 6, 7]), (0,[5, 6, 7])]
def shards38_53 : List (List (RootTag 8)) := [tags38_53_0, tags38_53_1, tags38_53_2, tags38_53_3, tags38_53_4, tags38_53_5]
theorem shardsOK38_53 : taggedRepresentatives tags38_3 0x0 =
    taggedRepresentatives shards38_53.flatten 0x0 := by decide +kernel

theorem shardValue38_53_0 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -5559920044405010364609260095795200 := by
  decide +kernel

theorem shardValue38_53_1 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -10776960431898754753030890010060800 := by
  decide +kernel

theorem shardValue38_53_2 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -25212217294001823733317001812480000 := by
  decide +kernel

theorem shardValue38_53_3 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -47654617779372048076845438736896000 := by
  decide +kernel

theorem shardValue38_53_4 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -42216461397916648396802957769984000 := by
  decide +kernel

theorem shardValue38_53_5 : orbitGramRoots 25 host38 3
    (taggedRepresentatives tags38_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -52794425335759018308366682187059200 := by
  decide +kernel

end Erdos23Certificate90H8Core
