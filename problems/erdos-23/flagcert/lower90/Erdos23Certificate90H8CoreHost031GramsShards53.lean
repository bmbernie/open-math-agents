import Erdos23Certificate90H8CoreHost031Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags31_53_0 : List (RootTag 8) := [(0,[0, 4, 5]), (0,[0, 4, 6]), (0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7])]
def tags31_53_1 : List (RootTag 8) := [(0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6])]
def tags31_53_2 : List (RootTag 8) := [(0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7])]
def tags31_53_3 : List (RootTag 8) := [(0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7])]
def tags31_53_4 : List (RootTag 8) := [(0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7])]
def tags31_53_5 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7])]
def tags31_53_6 : List (RootTag 8) := [(0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags31_53_7 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags31_53_8 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards31_53 : List (List (RootTag 8)) := [tags31_53_0, tags31_53_1, tags31_53_2, tags31_53_3, tags31_53_4, tags31_53_5, tags31_53_6, tags31_53_7, tags31_53_8]
theorem shardsOK31_53 : taggedRepresentatives tags31_3 0x0 =
    taggedRepresentatives shards31_53.flatten 0x0 := by decide +kernel

theorem shardValue31_53_0 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 31494796582674684147891282137088000 := by
  decide +kernel

theorem shardValue31_53_1 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 175339283792390020491691333820774400 := by
  decide +kernel

theorem shardValue31_53_2 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 217484003403232699768455302431488000 := by
  decide +kernel

theorem shardValue31_53_3 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -68192147235572582643391039534080000 := by
  decide +kernel

theorem shardValue31_53_4 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 160348773275471643286086034038374400 := by
  decide +kernel

theorem shardValue31_53_5 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -68192147235572582643391039534080000 := by
  decide +kernel

theorem shardValue31_53_6 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = -68192147235572582643391039534080000 := by
  decide +kernel

theorem shardValue31_53_7 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_7 0x0) (shortcutOrbit 128 autos53 coefficient53) = -102784200218045568569958740839987200 := by
  decide +kernel

theorem shardValue31_53_8 : orbitGramRoots 25 host31 3
    (taggedRepresentatives tags31_53_8 0x0) (shortcutOrbit 128 autos53 coefficient53) = -25169113774605511837534108342118400 := by
  decide +kernel

end Erdos23Certificate90H8Core
