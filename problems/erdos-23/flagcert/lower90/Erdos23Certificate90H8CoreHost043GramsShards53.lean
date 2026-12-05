import Erdos23Certificate90H8CoreHost043Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags43_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags43_53_1 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7])]
def tags43_53_2 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7])]
def tags43_53_3 : List (RootTag 8) := [(0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags43_53_4 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags43_53_5 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards43_53 : List (List (RootTag 8)) := [tags43_53_0, tags43_53_1, tags43_53_2, tags43_53_3, tags43_53_4, tags43_53_5]
theorem shardsOK43_53 : taggedRepresentatives tags43_3 0x0 =
    taggedRepresentatives shards43_53.flatten 0x0 := by decide +kernel

theorem shardValue43_53_0 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -39804384913773236998010073190656000 := by
  decide +kernel

theorem shardValue43_53_1 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -107044543029303636385588967198822400 := by
  decide +kernel

theorem shardValue43_53_2 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -72019307699318936080358174400768000 := by
  decide +kernel

theorem shardValue43_53_3 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -72019307699318936080358174400768000 := by
  decide +kernel

theorem shardValue43_53_4 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -72019307699318936080358174400768000 := by
  decide +kernel

theorem shardValue43_53_5 : orbitGramRoots 25 host43 3
    (taggedRepresentatives tags43_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -55872081426957627337772047920230400 := by
  decide +kernel

end Erdos23Certificate90H8Core
