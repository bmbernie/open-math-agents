import Erdos23Certificate90H8CoreHost002Tags
import Erdos23Certificate90H8CoreLeaf53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags2_53_0 : List (RootTag 8) := [(0,[0, 2, 4]), (0,[0, 2, 5]), (0,[0, 2, 6]), (0,[0, 2, 7]), (0,[0, 3, 4])]
def tags2_53_1 : List (RootTag 8) := [(0,[0, 3, 5]), (0,[0, 3, 6]), (0,[0, 3, 7]), (0,[0, 4, 5]), (0,[0, 4, 6])]
def tags2_53_2 : List (RootTag 8) := [(0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 4])]
def tags2_53_3 : List (RootTag 8) := [(0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 5])]
def tags2_53_4 : List (RootTag 8) := [(0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 4, 7])]
def tags2_53_5 : List (RootTag 8) := [(0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 4, 5]), (0,[2, 4, 6])]
def tags2_53_6 : List (RootTag 8) := [(0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5])]
def tags2_53_7 : List (RootTag 8) := [(0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7])]
def tags2_53_8 : List (RootTag 8) := [(0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards2_53 : List (List (RootTag 8)) := [tags2_53_0, tags2_53_1, tags2_53_2, tags2_53_3, tags2_53_4, tags2_53_5, tags2_53_6, tags2_53_7, tags2_53_8]
theorem shardsOK2_53 : taggedRepresentatives tags2_3 0x0 =
    taggedRepresentatives shards2_53.flatten 0x0 := by decide +kernel

theorem shardValue2_53_0 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_0 0x0) (orbitCoefficient autos53 coefficient53) = 12031221716182656270636954289920000 := by
  decide +kernel

theorem shardValue2_53_1 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_1 0x0) (orbitCoefficient autos53 coefficient53) = -552720364808585545363585138329600 := by
  decide +kernel

theorem shardValue2_53_2 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_2 0x0) (orbitCoefficient autos53 coefficient53) = -13136662445799827361364124566579200 := by
  decide +kernel

theorem shardValue2_53_3 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_3 0x0) (orbitCoefficient autos53 coefficient53) = 12031221716182656270636954289920000 := by
  decide +kernel

theorem shardValue2_53_4 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_4 0x0) (orbitCoefficient autos53 coefficient53) = -6844691405304206453363854852454400 := by
  decide +kernel

theorem shardValue2_53_5 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_5 0x0) (orbitCoefficient autos53 coefficient53) = -19428633486295448269364394280704000 := by
  decide +kernel

theorem shardValue2_53_6 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_6 0x0) (orbitCoefficient autos53 coefficient53) = -19428633486295448269364394280704000 := by
  decide +kernel

theorem shardValue2_53_7 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_7 0x0) (orbitCoefficient autos53 coefficient53) = -19428633486295448269364394280704000 := by
  decide +kernel

theorem shardValue2_53_8 : orbitGramRoots 25 host2 3
    (taggedRepresentatives tags2_53_8 0x0) (orbitCoefficient autos53 coefficient53) = 24995023282574061872021822708121600 := by
  decide +kernel

end Erdos23Certificate90H8Core
