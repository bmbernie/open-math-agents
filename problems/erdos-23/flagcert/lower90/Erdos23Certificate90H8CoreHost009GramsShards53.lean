import Erdos23Certificate90H8CoreHost009Tags
import Erdos23Certificate90H8CoreLeaf53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags9_53_0 : List (RootTag 8) := [(0,[0, 2, 5]), (0,[0, 2, 6]), (0,[0, 2, 7]), (0,[0, 3, 5]), (0,[0, 3, 6])]
def tags9_53_1 : List (RootTag 8) := [(0,[0, 3, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 4])]
def tags9_53_2 : List (RootTag 8) := [(0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 5])]
def tags9_53_3 : List (RootTag 8) := [(0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 4, 7])]
def tags9_53_4 : List (RootTag 8) := [(0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 4, 5]), (0,[2, 4, 6])]
def tags9_53_5 : List (RootTag 8) := [(0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5])]
def tags9_53_6 : List (RootTag 8) := [(0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7])]
def tags9_53_7 : List (RootTag 8) := [(0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards9_53 : List (List (RootTag 8)) := [tags9_53_0, tags9_53_1, tags9_53_2, tags9_53_3, tags9_53_4, tags9_53_5, tags9_53_6, tags9_53_7]
theorem shardsOK9_53 : taggedRepresentatives tags9_3 0x0 =
    taggedRepresentatives shards9_53.flatten 0x0 := by decide +kernel

theorem shardValue9_53_0 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_0 0x0) (orbitCoefficient autos53 coefficient53) = 8307969208406761445042071021056000 := by
  decide +kernel

theorem shardValue9_53_1 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_1 0x0) (orbitCoefficient autos53 coefficient53) = 28475681500578812372368175273932800 := by
  decide +kernel

theorem shardValue9_53_2 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_2 0x0) (orbitCoefficient autos53 coefficient53) = 12632609105153139463265877086822400 := by
  decide +kernel

theorem shardValue9_53_3 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_3 0x0) (orbitCoefficient autos53 coefficient53) = 38773457163910629506325922819430400 := by
  decide +kernel

theorem shardValue9_53_4 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_4 0x0) (orbitCoefficient autos53 coefficient53) = 1215177334297290646481203928985600 := by
  decide +kernel

theorem shardValue9_53_5 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_5 0x0) (orbitCoefficient autos53 coefficient53) = 2017240062573245636822460394291200 := by
  decide +kernel

theorem shardValue9_53_6 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_6 0x0) (orbitCoefficient autos53 coefficient53) = 2017240062573245636822460394291200 := by
  decide +kernel

theorem shardValue9_53_7 : orbitGramRoots 25 host9 3
    (taggedRepresentatives tags9_53_7 0x0) (orbitCoefficient autos53 coefficient53) = 9055572033322104549309821569075200 := by
  decide +kernel

end Erdos23Certificate90H8Core
