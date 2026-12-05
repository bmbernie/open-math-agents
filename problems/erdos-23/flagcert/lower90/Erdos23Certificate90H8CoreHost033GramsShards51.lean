import Erdos23Certificate90H8CoreHost033Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags33_51_0 : List (RootTag 8) := [(0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6]), (0,[1, 2, 5, 7])]
def tags33_51_1 : List (RootTag 8) := [(0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7])]
def tags33_51_2 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6])]
def tags33_51_3 : List (RootTag 8) := [(0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards33_51 : List (List (RootTag 8)) := [tags33_51_0, tags33_51_1, tags33_51_2, tags33_51_3]
theorem shardsOK33_51 : taggedRepresentatives tags33_4 0x0 =
    taggedRepresentatives shards33_51.flatten 0x0 := by decide +kernel

theorem shardValue33_51_0 : orbitGramRoots 25 host33 4
    (taggedRepresentatives tags33_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -912185495299052372347440050101893120 := by
  decide +kernel

theorem shardValue33_51_1 : orbitGramRoots 25 host33 4
    (taggedRepresentatives tags33_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -663809012193993500857475932486318080 := by
  decide +kernel

theorem shardValue33_51_2 : orbitGramRoots 25 host33 4
    (taggedRepresentatives tags33_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -678799424499349748992502563063710720 := by
  decide +kernel

theorem shardValue33_51_3 : orbitGramRoots 25 host33 4
    (taggedRepresentatives tags33_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -514640535949354859081723359061498880 := by
  decide +kernel

end Erdos23Certificate90H8Core
