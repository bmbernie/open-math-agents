import Erdos23Certificate90H8CoreHost040Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags40_53_0 : List (RootTag 8) := [(0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 7]), (0,[1, 3, 4])]
def tags40_53_1 : List (RootTag 8) := [(0,[1, 3, 5]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 7]), (0,[1, 5, 7])]
def tags40_53_2 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5])]
def tags40_53_3 : List (RootTag 8) := [(0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[3, 4, 5])]
def tags40_53_4 : List (RootTag 8) := [(0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[4, 5, 6])]
def tags40_53_5 : List (RootTag 8) := [(0,[4, 5, 7])]
def shards40_53 : List (List (RootTag 8)) := [tags40_53_0, tags40_53_1, tags40_53_2, tags40_53_3, tags40_53_4, tags40_53_5]
theorem shardsOK40_53 : taggedRepresentatives tags40_3 0x0 =
    taggedRepresentatives shards40_53.flatten 0x0 := by decide +kernel

theorem shardValue40_53_0 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 54968617185292874241946588601088000 := by
  decide +kernel

theorem shardValue40_53_1 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 99957845245868865647032233035520000 := by
  decide +kernel

theorem shardValue40_53_2 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 1270940460348658384193848676352000 := by
  decide +kernel

theorem shardValue40_53_3 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -33618623001118979426617875936768000 := by
  decide +kernel

theorem shardValue40_53_4 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -53222712360937583843909306810880000 := by
  decide +kernel

theorem shardValue40_53_5 : orbitGramRoots 25 host40 3
    (taggedRepresentatives tags40_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -8053373317285774154519179081113600 := by
  decide +kernel

end Erdos23Certificate90H8Core
