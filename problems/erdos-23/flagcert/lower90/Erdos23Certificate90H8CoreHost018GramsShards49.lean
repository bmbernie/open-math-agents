import Erdos23Certificate90H8CoreHost018Tags
import Erdos23Certificate90H8CoreTree49Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags18_49_0 : List (RootTag 8) := [(1,[0, 1, 2, 7]), (1,[0, 1, 3, 7]), (1,[2, 3, 0, 6]), (1,[2, 3, 0, 7]), (1,[0, 4, 2, 6]), (1,[0, 5, 2, 6]), (1,[0, 5, 2, 7]), (1,[0, 4, 3, 6]), (1,[0, 5, 3, 6])]
def tags18_49_1 : List (RootTag 8) := [(1,[0, 5, 3, 7]), (1,[0, 5, 6, 7]), (1,[2, 3, 1, 4]), (1,[2, 3, 1, 5]), (1,[2, 3, 1, 7]), (1,[1, 6, 2, 4]), (1,[4, 7, 1, 2]), (1,[1, 6, 2, 5]), (1,[1, 6, 2, 7])]
def tags18_49_2 : List (RootTag 8) := [(1,[1, 6, 3, 4]), (1,[4, 7, 1, 3]), (1,[1, 6, 3, 5]), (1,[1, 6, 3, 7]), (1,[1, 6, 4, 5]), (1,[4, 7, 1, 5]), (1,[1, 6, 5, 7]), (1,[2, 3, 4, 5]), (1,[2, 3, 4, 6])]
def tags18_49_3 : List (RootTag 8) := [(1,[2, 3, 5, 6]), (1,[2, 3, 5, 7]), (1,[2, 3, 6, 7]), (1,[4, 7, 2, 5]), (1,[4, 7, 2, 6]), (1,[4, 7, 3, 5]), (1,[4, 7, 3, 6]), (1,[4, 7, 5, 6])]
def shards18_49 : List (List (RootTag 8)) := [tags18_49_0, tags18_49_1, tags18_49_2, tags18_49_3]
theorem shardsOK18_49 : taggedRepresentatives tags18_4 0x1 =
    taggedRepresentatives shards18_49.flatten 0x1 := by decide +kernel

theorem shardValue18_49_0 : orbitGramRoots 25 host18 4
    (taggedRepresentatives tags18_49_0 0x1) (orbitCoefficient autos49 treeCoeff49) = -192749923966409529180420919380664320 := by
  decide +kernel

theorem shardValue18_49_1 : orbitGramRoots 25 host18 4
    (taggedRepresentatives tags18_49_1 0x1) (orbitCoefficient autos49 treeCoeff49) = 195656273038787936683854858007449600 := by
  decide +kernel

theorem shardValue18_49_2 : orbitGramRoots 25 host18 4
    (taggedRepresentatives tags18_49_2 0x1) (orbitCoefficient autos49 treeCoeff49) = -22205963980132320745389733775585280 := by
  decide +kernel

theorem shardValue18_49_3 : orbitGramRoots 25 host18 4
    (taggedRepresentatives tags18_49_3 0x1) (orbitCoefficient autos49 treeCoeff49) = -106660290631575901783057980580085760 := by
  decide +kernel

end Erdos23Certificate90H8Core
