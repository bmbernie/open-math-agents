import Erdos23Certificate90H8CoreHost197Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags197_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[2, 0, 4])]
def tags197_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 5]), (3,[6, 0, 7]), (3,[5, 1, 2])]
def tags197_48_2 : List (RootTag 8) := [(3,[3, 1, 4]), (3,[1, 3, 5]), (3,[3, 1, 7]), (3,[5, 1, 6]), (3,[4, 2, 3])]
def tags197_48_3 : List (RootTag 8) := [(3,[2, 4, 5]), (3,[5, 2, 6]), (3,[3, 4, 7]), (3,[7, 3, 6]), (3,[6, 5, 7])]
def shards197_48 : List (List (RootTag 8)) := [tags197_48_0, tags197_48_1, tags197_48_2, tags197_48_3]
theorem shardsOK197_48 : taggedRepresentatives tags197_3 0x3 =
    taggedRepresentatives shards197_48.flatten 0x3 := by decide +kernel

theorem shardValue197_48_0 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 53253023833388778923110221844070400 := by
  decide +kernel

theorem shardValue197_48_1 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 33794163136997224400693930186649600 := by
  decide +kernel

theorem shardValue197_48_2 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 19891914231219650227483703744716800 := by
  decide +kernel

theorem shardValue197_48_3 : orbitGramRoots 25 host197 3
    (taggedRepresentatives tags197_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 21096550309593574131271787710771200 := by
  decide +kernel

end Erdos23Certificate90H8Core
