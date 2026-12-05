import Erdos23Certificate90H8CoreHost036Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags36_53_0 : List (RootTag 8) := [(0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 3, 4])]
def tags36_53_1 : List (RootTag 8) := [(0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 5, 6])]
def tags36_53_2 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5])]
def tags36_53_3 : List (RootTag 8) := [(0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7])]
def tags36_53_4 : List (RootTag 8) := [(0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7])]
def tags36_53_5 : List (RootTag 8) := [(0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards36_53 : List (List (RootTag 8)) := [tags36_53_0, tags36_53_1, tags36_53_2, tags36_53_3, tags36_53_4, tags36_53_5]
theorem shardsOK36_53 : taggedRepresentatives tags36_3 0x0 =
    taggedRepresentatives shards36_53.flatten 0x0 := by decide +kernel

theorem shardValue36_53_0 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 24817044726436397836110925324032000 := by
  decide +kernel

theorem shardValue36_53_1 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 24817044726436397836110925324032000 := by
  decide +kernel

theorem shardValue36_53_2 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 20464026714549436587511135002163200 := by
  decide +kernel

theorem shardValue36_53_3 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 22606851867734713448922695100057600 := by
  decide +kernel

theorem shardValue36_53_4 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 21535439291142075018216915051110400 := by
  decide +kernel

theorem shardValue36_53_5 : orbitGramRoots 25 host36 3
    (taggedRepresentatives tags36_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 23678264444327351879628475149004800 := by
  decide +kernel

end Erdos23Certificate90H8Core
