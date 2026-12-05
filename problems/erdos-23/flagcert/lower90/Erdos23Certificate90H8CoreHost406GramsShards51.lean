import Erdos23Certificate90H8CoreHost406Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags406_51_0 : List (RootTag 8) := [(0,[1, 2, 5, 6]), (0,[1, 2, 5, 7]), (0,[1, 2, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 5, 6, 7])]
def shards406_51 : List (List (RootTag 8)) := [tags406_51_0]
theorem shardsOK406_51 : taggedRepresentatives tags406_4 0x0 =
    taggedRepresentatives shards406_51.flatten 0x0 := by decide +kernel

theorem shardValue406_51_0 : orbitGramRoots 25 host406 4
    (taggedRepresentatives tags406_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = 390788588539715733944821655694581760 := by
  decide +kernel

end Erdos23Certificate90H8Core
