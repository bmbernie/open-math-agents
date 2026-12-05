import Erdos23Certificate90H8CoreHost037Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags37_51_0 : List (RootTag 8) := [(0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 7])]
def tags37_51_1 : List (RootTag 8) := [(0,[1, 4, 5, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6]), (0,[2, 4, 5, 7])]
def tags37_51_2 : List (RootTag 8) := [(0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards37_51 : List (List (RootTag 8)) := [tags37_51_0, tags37_51_1, tags37_51_2]
theorem shardsOK37_51 : taggedRepresentatives tags37_4 0x0 =
    taggedRepresentatives shards37_51.flatten 0x0 := by decide +kernel

theorem shardValue37_51_0 : orbitGramRoots 25 host37 4
    (taggedRepresentatives tags37_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = 576129390615860383500854410302535680 := by
  decide +kernel

theorem shardValue37_51_1 : orbitGramRoots 25 host37 4
    (taggedRepresentatives tags37_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -83967151124568825793157817783628800 := by
  decide +kernel

theorem shardValue37_51_2 : orbitGramRoots 25 host37 4
    (taggedRepresentatives tags37_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = 151237449245019831496770608167296000 := by
  decide +kernel

end Erdos23Certificate90H8Core
