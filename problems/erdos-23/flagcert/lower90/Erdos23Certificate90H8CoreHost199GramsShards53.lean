import Erdos23Certificate90H8CoreHost199Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags199_53_0 : List (RootTag 8) := [(0,[0, 3, 4]), (0,[0, 3, 5]), (0,[0, 3, 6]), (0,[0, 3, 7]), (0,[0, 4, 6])]
def tags199_53_1 : List (RootTag 8) := [(0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 4])]
def tags199_53_2 : List (RootTag 8) := [(0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 4, 6]), (0,[1, 4, 7])]
def tags199_53_3 : List (RootTag 8) := [(0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 4, 6]), (0,[2, 4, 7])]
def tags199_53_4 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 6]), (0,[3, 4, 7])]
def tags199_53_5 : List (RootTag 8) := [(0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards199_53 : List (List (RootTag 8)) := [tags199_53_0, tags199_53_1, tags199_53_2, tags199_53_3, tags199_53_4, tags199_53_5]
theorem shardsOK199_53 : taggedRepresentatives tags199_3 0x0 =
    taggedRepresentatives shards199_53.flatten 0x0 := by decide +kernel

theorem shardValue199_53_0 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 122333428793447140152669370137907200 := by
  decide +kernel

theorem shardValue199_53_1 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 49051722632454129707764149309235200 := by
  decide +kernel

theorem shardValue199_53_2 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 105958386657208504232702502395443200 := by
  decide +kernel

theorem shardValue199_53_3 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 32676680496215493787797281566771200 := by
  decide +kernel

theorem shardValue199_53_4 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 32676680496215493787797281566771200 := by
  decide +kernel

theorem shardValue199_53_5 : orbitGramRoots 25 host199 3
    (taggedRepresentatives tags199_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 127925127105815424189135975788390400 := by
  decide +kernel

end Erdos23Certificate90H8Core
