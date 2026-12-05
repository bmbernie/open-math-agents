import Erdos23Certificate90H8CoreHost030Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags30_51_0 : List (RootTag 8) := [(0,[0, 3, 4, 5]), (0,[0, 3, 4, 6]), (0,[0, 3, 4, 7]), (0,[0, 3, 5, 6]), (0,[0, 3, 5, 7]), (0,[0, 3, 6, 7]), (0,[0, 4, 5, 6]), (0,[0, 4, 5, 7]), (0,[0, 4, 6, 7])]
def tags30_51_1 : List (RootTag 8) := [(0,[0, 5, 6, 7]), (0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6])]
def tags30_51_2 : List (RootTag 8) := [(0,[1, 2, 5, 7]), (0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6])]
def tags30_51_3 : List (RootTag 8) := [(0,[1, 4, 5, 7]), (0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7])]
def tags30_51_4 : List (RootTag 8) := [(0,[2, 4, 5, 6]), (0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards30_51 : List (List (RootTag 8)) := [tags30_51_0, tags30_51_1, tags30_51_2, tags30_51_3, tags30_51_4]
theorem shardsOK30_51 : taggedRepresentatives tags30_4 0x0 =
    taggedRepresentatives shards30_51.flatten 0x0 := by decide +kernel

theorem shardValue30_51_0 : orbitGramRoots 25 host30 4
    (taggedRepresentatives tags30_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -524617065557333523311930163563950080 := by
  decide +kernel

theorem shardValue30_51_1 : orbitGramRoots 25 host30 4
    (taggedRepresentatives tags30_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -73647256428317517528663328689745920 := by
  decide +kernel

theorem shardValue30_51_2 : orbitGramRoots 25 host30 4
    (taggedRepresentatives tags30_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -393775855926879134013428931662131200 := by
  decide +kernel

theorem shardValue30_51_3 : orbitGramRoots 25 host30 4
    (taggedRepresentatives tags30_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -501347234681075881787050062328320000 := by
  decide +kernel

theorem shardValue30_51_4 : orbitGramRoots 25 host30 4
    (taggedRepresentatives tags30_51_4 0x0) (orbitCoefficient autos51 treeCoeff51) = 883110860376572667801134840467046400 := by
  decide +kernel

end Erdos23Certificate90H8Core
