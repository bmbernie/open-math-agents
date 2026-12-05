import Erdos23Certificate90H8CoreHost008Tags
import Erdos23Certificate90H8CoreLeaf53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags8_53_0 : List (RootTag 8) := [(0,[0, 2, 4]), (0,[0, 2, 5]), (0,[0, 3, 4]), (0,[0, 3, 5]), (0,[0, 3, 7])]
def tags8_53_1 : List (RootTag 8) := [(0,[0, 4, 7]), (0,[0, 5, 7]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6])]
def tags8_53_2 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 6])]
def tags8_53_3 : List (RootTag 8) := [(0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 4, 6])]
def tags8_53_4 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7])]
def tags8_53_5 : List (RootTag 8) := [(0,[3, 6, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards8_53 : List (List (RootTag 8)) := [tags8_53_0, tags8_53_1, tags8_53_2, tags8_53_3, tags8_53_4, tags8_53_5]
theorem shardsOK8_53 : taggedRepresentatives tags8_3 0x0 =
    taggedRepresentatives shards8_53.flatten 0x0 := by decide +kernel

theorem shardValue8_53_0 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_0 0x0) (orbitCoefficient autos53 coefficient53) = 666710816575851253759174571980800 := by
  decide +kernel

theorem shardValue8_53_1 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_1 0x0) (orbitCoefficient autos53 coefficient53) = -48191659320117806287834166478489600 := by
  decide +kernel

theorem shardValue8_53_2 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_2 0x0) (orbitCoefficient autos53 coefficient53) = -60177966719209094741451307978752000 := by
  decide +kernel

theorem shardValue8_53_3 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_3 0x0) (orbitCoefficient autos53 coefficient53) = -49973257461097263012240757385318400 := by
  decide +kernel

theorem shardValue8_53_4 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_4 0x0) (orbitCoefficient autos53 coefficient53) = -60217910652435338529067485673267200 := by
  decide +kernel

theorem shardValue8_53_5 : orbitGramRoots 25 host8 3
    (taggedRepresentatives tags8_53_5 0x0) (orbitCoefficient autos53 coefficient53) = -13686066420885834660484196363366400 := by
  decide +kernel

end Erdos23Certificate90H8Core
