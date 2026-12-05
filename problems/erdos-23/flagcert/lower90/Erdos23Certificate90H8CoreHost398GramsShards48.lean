import Erdos23Certificate90H8CoreHost398Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags398_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags398_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6]), (3,[5, 0, 3])]
def tags398_48_2 : List (RootTag 8) := [(3,[5, 0, 4]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4])]
def tags398_48_3 : List (RootTag 8) := [(3,[3, 1, 5]), (3,[1, 3, 6]), (3,[4, 1, 5]), (3,[1, 4, 6]), (3,[6, 1, 7])]
def tags398_48_4 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6])]
def tags398_48_5 : List (RootTag 8) := [(3,[6, 2, 7]), (3,[5, 3, 4])]
def shards398_48 : List (List (RootTag 8)) := [tags398_48_0, tags398_48_1, tags398_48_2, tags398_48_3, tags398_48_4, tags398_48_5]
theorem shardsOK398_48 : taggedRepresentatives tags398_3 0x3 =
    taggedRepresentatives shards398_48.flatten 0x3 := by decide +kernel

theorem shardValue398_48_0 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 36286737678679361834284476909926400 := by
  decide +kernel

theorem shardValue398_48_1 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 36286737678679361834284476909926400 := by
  decide +kernel

theorem shardValue398_48_2 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue398_48_3 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 57749235260290144019535866605056000 := by
  decide +kernel

theorem shardValue398_48_4 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 72573475357358723668568953819852800 := by
  decide +kernel

theorem shardValue398_48_5 : orbitGramRoots 25 host398 3
    (taggedRepresentatives tags398_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -14824240097068579649033087214796800 := by
  decide +kernel

end Erdos23Certificate90H8Core
