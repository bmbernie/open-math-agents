import Erdos23Certificate90H8CoreHost409Tags
import Erdos23Certificate90H8CorePack48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags409_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags409_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags409_48_2 : List (RootTag 8) := [(3,[2, 0, 7]), (3,[5, 0, 3]), (3,[6, 0, 3]), (3,[5, 0, 4]), (3,[6, 0, 4])]
def tags409_48_3 : List (RootTag 8) := [(3,[0, 5, 6]), (3,[5, 0, 7]), (3,[6, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags409_48_4 : List (RootTag 8) := [(3,[7, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 6]), (3,[1, 3, 7])]
def tags409_48_5 : List (RootTag 8) := [(3,[4, 1, 5]), (3,[4, 1, 6]), (3,[1, 4, 7]), (3,[7, 1, 5]), (3,[7, 1, 6])]
def tags409_48_6 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[3, 2, 6]), (3,[2, 3, 7]), (3,[4, 2, 5])]
def tags409_48_7 : List (RootTag 8) := [(3,[4, 2, 6]), (3,[2, 4, 7]), (3,[7, 2, 5]), (3,[7, 2, 6]), (3,[5, 3, 4])]
def tags409_48_8 : List (RootTag 8) := [(3,[6, 3, 4]), (3,[3, 5, 6]), (3,[5, 3, 7]), (3,[6, 3, 7]), (3,[4, 5, 6])]
def tags409_48_9 : List (RootTag 8) := [(3,[5, 4, 7]), (3,[6, 4, 7]), (3,[7, 5, 6])]
def shards409_48 : List (List (RootTag 8)) := [tags409_48_0, tags409_48_1, tags409_48_2, tags409_48_3, tags409_48_4, tags409_48_5, tags409_48_6, tags409_48_7, tags409_48_8, tags409_48_9]
theorem shardsOK409_48 : taggedRepresentatives tags409_3 0x3 =
    taggedRepresentatives shards409_48.flatten 0x3 := by decide +kernel

theorem shardValue409_48_0 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_0 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_1 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_1 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_2 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_2 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_3 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_3 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_4 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_4 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_5 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_5 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_6 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_6 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_7 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_7 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_8 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_8 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

theorem shardValue409_48_9 : orbitGramRoots 25 host409 3
    (taggedRepresentatives tags409_48_9 0x3) (orbitCoefficient autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
