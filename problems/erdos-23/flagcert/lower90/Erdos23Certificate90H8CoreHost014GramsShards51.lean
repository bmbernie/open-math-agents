import Erdos23Certificate90H8CoreHost014Tags
import Erdos23Certificate90H8CorePack51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags14_51_0 : List (RootTag 8) := [(0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 5, 6]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7])]
def tags14_51_1 : List (RootTag 8) := [(0,[1, 4, 5, 6]), (0,[1, 4, 5, 7]), (0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 4, 5, 6]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7])]
def tags14_51_2 : List (RootTag 8) := [(0,[4, 5, 6, 7])]
def shards14_51 : List (List (RootTag 8)) := [tags14_51_0, tags14_51_1, tags14_51_2]
theorem shardsOK14_51 : taggedRepresentatives tags14_4 0x0 =
    taggedRepresentatives shards14_51.flatten 0x0 := by decide +kernel

theorem shardValue14_51_0 : orbitGramRoots 25 host14 4
    (taggedRepresentatives tags14_51_0 0x0) (orbitCoefficient autos51 packCoeff51) = 103746640844181691708981876600657920 := by
  decide +kernel

theorem shardValue14_51_1 : orbitGramRoots 25 host14 4
    (taggedRepresentatives tags14_51_1 0x0) (orbitCoefficient autos51 packCoeff51) = -171442530220822335870560404912189440 := by
  decide +kernel

theorem shardValue14_51_2 : orbitGramRoots 25 host14 4
    (taggedRepresentatives tags14_51_2 0x0) (orbitCoefficient autos51 packCoeff51) = -72225995899693166042882297512273920 := by
  decide +kernel

end Erdos23Certificate90H8Core
