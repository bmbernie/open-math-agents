import Erdos23Certificate90H8CoreHost001Tags
import Erdos23Certificate90H8CoreLeaf53

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags1_53_0 : List (RootTag 8) := [(0,[0, 2, 3]), (0,[0, 2, 4]), (0,[0, 2, 5]), (0,[0, 2, 6]), (0,[0, 2, 7])]
def tags1_53_1 : List (RootTag 8) := [(0,[0, 3, 4]), (0,[0, 3, 5]), (0,[0, 3, 6]), (0,[0, 3, 7]), (0,[0, 4, 5])]
def tags1_53_2 : List (RootTag 8) := [(0,[0, 4, 6]), (0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7])]
def tags1_53_3 : List (RootTag 8) := [(0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7])]
def tags1_53_4 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5])]
def tags1_53_5 : List (RootTag 8) := [(0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7])]
def tags1_53_6 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5])]
def tags1_53_7 : List (RootTag 8) := [(0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7])]
def tags1_53_8 : List (RootTag 8) := [(0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7])]
def tags1_53_9 : List (RootTag 8) := [(0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards1_53 : List (List (RootTag 8)) := [tags1_53_0, tags1_53_1, tags1_53_2, tags1_53_3, tags1_53_4, tags1_53_5, tags1_53_6, tags1_53_7, tags1_53_8, tags1_53_9]
theorem shardsOK1_53 : taggedRepresentatives tags1_3 0x0 =
    taggedRepresentatives shards1_53.flatten 0x0 := by decide +kernel

theorem shardValue1_53_0 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_0 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_1 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_1 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_2 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_2 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_3 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_3 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_4 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_4 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_5 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_5 0x0) (orbitCoefficient autos53 coefficient53) = -21691690106479977054916710397440000 := by
  decide +kernel

theorem shardValue1_53_6 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_6 0x0) (orbitCoefficient autos53 coefficient53) = 7028748455982221597835365381376000 := by
  decide +kernel

theorem shardValue1_53_7 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_7 0x0) (orbitCoefficient autos53 coefficient53) = 7028748455982221597835365381376000 := by
  decide +kernel

theorem shardValue1_53_8 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_8 0x0) (orbitCoefficient autos53 coefficient53) = 7028748455982221597835365381376000 := by
  decide +kernel

theorem shardValue1_53_9 : orbitGramRoots 25 host1 3
    (taggedRepresentatives tags1_53_9 0x0) (orbitCoefficient autos53 coefficient53) = 7028748455982221597835365381376000 := by
  decide +kernel

end Erdos23Certificate90H8Core
