import Erdos23Certificate90H8CoreHost024Tags
import Erdos23Certificate90H8CorePack51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags24_51_0 : List (RootTag 8) := [(0,[0, 2, 5, 7]), (0,[0, 3, 5, 6]), (0,[0, 3, 5, 7]), (0,[0, 3, 6, 7]), (0,[0, 5, 6, 7]), (0,[1, 2, 4, 7]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 6, 7])]
def tags24_51_1 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[2, 4, 5, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards24_51 : List (List (RootTag 8)) := [tags24_51_0, tags24_51_1]
theorem shardsOK24_51 : taggedRepresentatives tags24_4 0x0 =
    taggedRepresentatives shards24_51.flatten 0x0 := by decide +kernel

theorem shardValue24_51_0 : orbitGramRoots 25 host24 4
    (taggedRepresentatives tags24_51_0 0x0) (orbitCoefficient autos51 packCoeff51) = -77288639564164269293928772960842240 := by
  decide +kernel

theorem shardValue24_51_1 : orbitGramRoots 25 host24 4
    (taggedRepresentatives tags24_51_1 0x0) (orbitCoefficient autos51 packCoeff51) = 38387605582657649946719642735331840 := by
  decide +kernel

end Erdos23Certificate90H8Core
