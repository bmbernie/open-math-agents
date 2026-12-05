import Erdos23Certificate90H8CoreHost017Tags
import Erdos23Certificate90H8CoreTree49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags17_49_0 : List (RootTag 8) := [(1,[0, 1, 3, 7]), (1,[2, 3, 0, 6]), (1,[0, 4, 2, 6]), (1,[0, 5, 2, 6]), (1,[2, 7, 0, 6]), (1,[0, 4, 3, 6]), (1,[0, 4, 3, 7]), (1,[0, 5, 3, 6]), (1,[0, 5, 3, 7])]
def tags17_49_1 : List (RootTag 8) := [(1,[0, 4, 6, 7]), (1,[0, 5, 6, 7]), (1,[2, 3, 1, 4]), (1,[2, 3, 1, 5]), (1,[1, 6, 2, 4]), (1,[2, 7, 1, 4]), (1,[1, 6, 2, 5]), (1,[2, 7, 1, 5]), (1,[1, 6, 3, 4])]
def tags17_49_2 : List (RootTag 8) := [(1,[1, 6, 3, 5]), (1,[1, 6, 3, 7]), (1,[1, 6, 4, 5]), (1,[1, 6, 4, 7]), (1,[1, 6, 5, 7]), (1,[2, 3, 4, 5]), (1,[2, 3, 4, 6]), (1,[2, 3, 5, 6]), (1,[2, 7, 4, 5])]
def tags17_49_3 : List (RootTag 8) := [(1,[2, 7, 4, 6]), (1,[2, 7, 5, 6])]
def shards17_49 : List (List (RootTag 8)) := [tags17_49_0, tags17_49_1, tags17_49_2, tags17_49_3]
theorem shardsOK17_49 : taggedRepresentatives tags17_4 0x1 =
    taggedRepresentatives shards17_49.flatten 0x1 := by decide +kernel

theorem shardValue17_49_0 : orbitGramRoots 25 host17 4
    (taggedRepresentatives tags17_49_0 0x1) (orbitCoefficient autos49 treeCoeff49) = 644510132984239706983571471800442880 := by
  decide +kernel

theorem shardValue17_49_1 : orbitGramRoots 25 host17 4
    (taggedRepresentatives tags17_49_1 0x1) (orbitCoefficient autos49 treeCoeff49) = 930086204630061260968988980984565760 := by
  decide +kernel

theorem shardValue17_49_2 : orbitGramRoots 25 host17 4
    (taggedRepresentatives tags17_49_2 0x1) (orbitCoefficient autos49 treeCoeff49) = -234861374644783507464534101636628480 := by
  decide +kernel

theorem shardValue17_49_3 : orbitGramRoots 25 host17 4
    (taggedRepresentatives tags17_49_3 0x1) (orbitCoefficient autos49 treeCoeff49) = 66848580395974904077173188086456320 := by
  decide +kernel

end Erdos23Certificate90H8Core
