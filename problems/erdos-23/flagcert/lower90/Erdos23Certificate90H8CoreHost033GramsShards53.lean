import Erdos23Certificate90H8CoreHost033Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags33_53_0 : List (RootTag 8) := [(0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6])]
def tags33_53_1 : List (RootTag 8) := [(0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7])]
def tags33_53_2 : List (RootTag 8) := [(0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7])]
def tags33_53_3 : List (RootTag 8) := [(0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7])]
def tags33_53_4 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7])]
def tags33_53_5 : List (RootTag 8) := [(0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags33_53_6 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags33_53_7 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards33_53 : List (List (RootTag 8)) := [tags33_53_0, tags33_53_1, tags33_53_2, tags33_53_3, tags33_53_4, tags33_53_5, tags33_53_6, tags33_53_7]
theorem shardsOK33_53 : taggedRepresentatives tags33_3 0x0 =
    taggedRepresentatives shards33_53.flatten 0x0 := by decide +kernel

theorem shardValue33_53_0 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 101309844325597484440957345698969600 := by
  decide +kernel

theorem shardValue33_53_1 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 131648885212041528626656376299468800 := by
  decide +kernel

theorem shardValue33_53_2 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 162414896016571961947459921542758400 := by
  decide +kernel

theorem shardValue33_53_3 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 71096287842316863372058490577715200 := by
  decide +kernel

theorem shardValue33_53_4 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 162414896016571961947459921542758400 := by
  decide +kernel

theorem shardValue33_53_5 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 101862298646847296692862035821004800 := by
  decide +kernel

theorem shardValue33_53_6 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = 72075712081653064759067695342540800 := by
  decide +kernel

theorem shardValue33_53_7 : orbitGramRoots 25 host33 3
    (taggedRepresentatives tags33_53_7 0x0) (shortcutOrbit 128 autos53 coefficient53) = -21916416005504186200945192364544000 := by
  decide +kernel

end Erdos23Certificate90H8Core
