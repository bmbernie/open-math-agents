import Erdos23Certificate90H8CoreHost035Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags35_51_0 : List (RootTag 8) := [(0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6]), (0,[1, 2, 5, 7])]
def tags35_51_1 : List (RootTag 8) := [(0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7])]
def tags35_51_2 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6])]
def tags35_51_3 : List (RootTag 8) := [(0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards35_51 : List (List (RootTag 8)) := [tags35_51_0, tags35_51_1, tags35_51_2, tags35_51_3]
theorem shardsOK35_51 : taggedRepresentatives tags35_4 0x0 =
    taggedRepresentatives shards35_51.flatten 0x0 := by decide +kernel

theorem shardValue35_51_0 : orbitGramRoots 25 host35 4
    (taggedRepresentatives tags35_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -6320309548496668161664211422418534400 := by
  decide +kernel

theorem shardValue35_51_1 : orbitGramRoots 25 host35 4
    (taggedRepresentatives tags35_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -6320309548496668161664211422418534400 := by
  decide +kernel

theorem shardValue35_51_2 : orbitGramRoots 25 host35 4
    (taggedRepresentatives tags35_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -6320309548496668161664211422418534400 := by
  decide +kernel

theorem shardValue35_51_3 : orbitGramRoots 25 host35 4
    (taggedRepresentatives tags35_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -5618052931997038365923743486594252800 := by
  decide +kernel

end Erdos23Certificate90H8Core
