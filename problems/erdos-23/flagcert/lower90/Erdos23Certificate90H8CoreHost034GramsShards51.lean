import Erdos23Certificate90H8CoreHost034Tags
import Erdos23Certificate90H8CoreTree51Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags34_51_0 : List (RootTag 8) := [(0,[1, 2, 3, 4]), (0,[1, 2, 3, 5]), (0,[1, 2, 3, 6]), (0,[1, 2, 3, 7]), (0,[1, 2, 4, 5]), (0,[1, 2, 4, 6]), (0,[1, 2, 4, 7]), (0,[1, 2, 5, 6]), (0,[1, 2, 5, 7])]
def tags34_51_1 : List (RootTag 8) := [(0,[1, 2, 6, 7]), (0,[1, 3, 4, 5]), (0,[1, 3, 4, 6]), (0,[1, 3, 4, 7]), (0,[1, 3, 5, 6]), (0,[1, 3, 5, 7]), (0,[1, 3, 6, 7]), (0,[1, 4, 5, 6]), (0,[1, 4, 5, 7])]
def tags34_51_2 : List (RootTag 8) := [(0,[1, 4, 6, 7]), (0,[1, 5, 6, 7]), (0,[2, 3, 4, 5]), (0,[2, 3, 4, 6]), (0,[2, 3, 4, 7]), (0,[2, 3, 5, 6]), (0,[2, 3, 5, 7]), (0,[2, 3, 6, 7]), (0,[2, 4, 5, 6])]
def tags34_51_3 : List (RootTag 8) := [(0,[2, 4, 5, 7]), (0,[2, 4, 6, 7]), (0,[2, 5, 6, 7]), (0,[3, 4, 5, 6]), (0,[3, 4, 5, 7]), (0,[3, 4, 6, 7]), (0,[3, 5, 6, 7]), (0,[4, 5, 6, 7])]
def shards34_51 : List (List (RootTag 8)) := [tags34_51_0, tags34_51_1, tags34_51_2, tags34_51_3]
theorem shardsOK34_51 : taggedRepresentatives tags34_4 0x0 =
    taggedRepresentatives shards34_51.flatten 0x0 := by decide +kernel

theorem shardValue34_51_0 : orbitGramRoots 25 host34 4
    (taggedRepresentatives tags34_51_0 0x0) (orbitCoefficient autos51 treeCoeff51) = -2740788799904627281185704804371230720 := by
  decide +kernel

theorem shardValue34_51_1 : orbitGramRoots 25 host34 4
    (taggedRepresentatives tags34_51_1 0x0) (orbitCoefficient autos51 treeCoeff51) = -1803284097220468760332168584715898880 := by
  decide +kernel

theorem shardValue34_51_2 : orbitGramRoots 25 host34 4
    (taggedRepresentatives tags34_51_2 0x0) (orbitCoefficient autos51 treeCoeff51) = -1803284097220468760332168584715898880 := by
  decide +kernel

theorem shardValue34_51_3 : orbitGramRoots 25 host34 4
    (taggedRepresentatives tags34_51_3 0x0) (orbitCoefficient autos51 treeCoeff51) = -404996521877325232537964683521208320 := by
  decide +kernel

end Erdos23Certificate90H8Core
