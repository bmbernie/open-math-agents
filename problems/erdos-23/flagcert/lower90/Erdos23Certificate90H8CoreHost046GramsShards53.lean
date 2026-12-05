import Erdos23Certificate90H8CoreHost046Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags46_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags46_53_1 : List (RootTag 8) := [(0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 6])]
def tags46_53_2 : List (RootTag 8) := [(0,[1, 4, 7]), (0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 7])]
def tags46_53_3 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 7]), (0,[2, 5, 7]), (0,[3, 4, 5]), (0,[3, 4, 6])]
def tags46_53_4 : List (RootTag 8) := [(0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6])]
def tags46_53_5 : List (RootTag 8) := [(0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards46_53 : List (List (RootTag 8)) := [tags46_53_0, tags46_53_1, tags46_53_2, tags46_53_3, tags46_53_4, tags46_53_5]
theorem shardsOK46_53 : taggedRepresentatives tags46_3 0x0 =
    taggedRepresentatives shards46_53.flatten 0x0 := by decide +kernel

theorem shardValue46_53_0 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -22984045831870471576707849712742400 := by
  decide +kernel

theorem shardValue46_53_1 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -15620153197196554760051789579827200 := by
  decide +kernel

theorem shardValue46_53_2 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -31644766514815182565944006067660800 := by
  decide +kernel

theorem shardValue46_53_3 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -35807713084083160988855491148236800 := by
  decide +kernel

theorem shardValue46_53_4 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 42467539871627809253207491524710400 := by
  decide +kernel

theorem shardValue46_53_5 : orbitGramRoots 25 host46 3
    (taggedRepresentatives tags46_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 44504413149689313237675662981068800 := by
  decide +kernel

end Erdos23Certificate90H8Core
