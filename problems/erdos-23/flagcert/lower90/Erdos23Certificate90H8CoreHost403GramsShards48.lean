import Erdos23Certificate90H8CoreHost403Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags403_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags403_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags403_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[6, 0, 3]), (3,[5, 0, 4]), (3,[6, 0, 4])]
def tags403_48_3 : List (RootTag 8) := [(3,[0, 5, 6]), (3,[0, 5, 7]), (3,[0, 6, 7]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags403_48_4 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 6]), (3,[4, 1, 5]), (3,[4, 1, 6])]
def tags403_48_5 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[3, 2, 6]), (3,[4, 2, 5]), (3,[4, 2, 6])]
def tags403_48_6 : List (RootTag 8) := [(3,[5, 3, 4]), (3,[6, 3, 4]), (3,[3, 5, 6]), (3,[4, 5, 6])]
def shards403_48 : List (List (RootTag 8)) := [tags403_48_0, tags403_48_1, tags403_48_2, tags403_48_3, tags403_48_4, tags403_48_5, tags403_48_6]
theorem shardsOK403_48 : taggedRepresentatives tags403_3 0x3 =
    taggedRepresentatives shards403_48.flatten 0x3 := by decide +kernel

theorem shardValue403_48_0 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 28082649438736560122566208070758400 := by
  decide +kernel

theorem shardValue403_48_1 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 57635518713575258387914720409548800 := by
  decide +kernel

theorem shardValue403_48_2 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 85718168152311818510480928480307200 := by
  decide +kernel

theorem shardValue403_48_3 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 59105738549677396530697024677580800 := by
  decide +kernel

theorem shardValue403_48_4 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue403_48_5 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue403_48_6 : orbitGramRoots 25 host403 3
    (taggedRepresentatives tags403_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
