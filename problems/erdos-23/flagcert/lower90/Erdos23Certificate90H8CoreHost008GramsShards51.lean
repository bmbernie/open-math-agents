import Erdos23Certificate90H8CoreHost008Tags
import Erdos23Certificate90H8CorePack51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags8_51_0 : List (RootTag 8) := [(0,[0, 3, 4, 7]), (0,[0, 3, 5, 7]), (0,[1, 2, 4, 6]), (0,[1, 2, 5, 6]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7])]
def tags8_51_1 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7])]
def shards8_51 : List (List (RootTag 8)) := [tags8_51_0, tags8_51_1]
theorem shardsOK8_51 : taggedRepresentatives tags8_4 0x0 =
    taggedRepresentatives shards8_51.flatten 0x0 := by decide +kernel

theorem shardValue8_51_0 : orbitGramRoots 25 host8 4
    (taggedRepresentatives tags8_51_0 0x0) (orbitCoefficient autos51 packCoeff51) = 49148915870687688340065351806484480 := by
  decide +kernel

theorem shardValue8_51_1 : orbitGramRoots 25 host8 4
    (taggedRepresentatives tags8_51_1 0x0) (orbitCoefficient autos51 packCoeff51) = -107220873691427430131916497160560640 := by
  decide +kernel

end Erdos23Certificate90H8Core
