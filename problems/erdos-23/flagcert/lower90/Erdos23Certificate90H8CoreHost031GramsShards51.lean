import Erdos23Certificate90H8CoreHost031Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags31_51_0 : List (RootTag 8) := [(0,[0, 4, 5, 6]), (0,[0, 4, 5, 7]), (0,[0, 4, 6, 7]), (0,[0, 5, 6, 7]), (0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5])]
def tags31_51_1 : List (RootTag 8) := [(0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6]), (0,[1, 2, 5, 7]), (0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6])]
def tags31_51_2 : List (RootTag 8) := [(0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7]), (0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7])]
def tags31_51_3 : List (RootTag 8) := [(0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6]), (0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7])]
def tags31_51_4 : List (RootTag 8) := [(0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards31_51 : List (List (RootTag 8)) := [tags31_51_0, tags31_51_1, tags31_51_2, tags31_51_3, tags31_51_4]
theorem shardsOK31_51 : taggedRepresentatives tags31_4 0x0 =
    taggedRepresentatives shards31_51.flatten 0x0 := by decide +kernel

theorem shardValue31_51_0 : orbitGramRoots 25 host31 4
    (taggedRepresentatives tags31_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -573348090635142124037853899112038400 := by
  decide +kernel

theorem shardValue31_51_1 : orbitGramRoots 25 host31 4
    (taggedRepresentatives tags31_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -228962515887274802368081396429209600 := by
  decide +kernel

theorem shardValue31_51_2 : orbitGramRoots 25 host31 4
    (taggedRepresentatives tags31_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -362128983355773773521856456375500800 := by
  decide +kernel

theorem shardValue31_51_3 : orbitGramRoots 25 host31 4
    (taggedRepresentatives tags31_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -428712217090023259098743986348646400 := by
  decide +kernel

theorem shardValue31_51_4 : orbitGramRoots 25 host31 4
    (taggedRepresentatives tags31_51_4 0x0) (orbitCoefficient autos51 treeCoeff51) = -60598889693013494040792148837785600 := by
  decide +kernel

end Erdos23Certificate90H8Core
