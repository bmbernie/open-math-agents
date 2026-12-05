import Erdos23Certificate90H8CoreHost195Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags195_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 7]), (1,[3, 4, 0])]
def tags195_54_1 : List (RootTag 8) := [(1,[0, 6, 3]), (1,[0, 6, 4]), (1,[1, 3, 2]), (1,[2, 4, 1]), (1,[1, 3, 6])]
def tags195_54_2 : List (RootTag 8) := [(1,[1, 3, 7]), (1,[1, 5, 4]), (1,[1, 5, 7]), (1,[6, 7, 1]), (1,[2, 5, 3])]
def tags195_54_3 : List (RootTag 8) := [(1,[2, 4, 6]), (1,[2, 4, 7]), (1,[2, 5, 7]), (1,[6, 7, 2]), (1,[3, 4, 5])]
def tags195_54_4 : List (RootTag 8) := [(1,[3, 4, 6]), (1,[3, 4, 7]), (1,[5, 6, 3]), (1,[6, 7, 3]), (1,[5, 6, 4])]
def tags195_54_5 : List (RootTag 8) := [(1,[6, 7, 4])]
def shards195_54 : List (List (RootTag 8)) := [tags195_54_0, tags195_54_1, tags195_54_2, tags195_54_3, tags195_54_4, tags195_54_5]
theorem shardsOK195_54 : taggedRepresentatives tags195_3 0x1 =
    taggedRepresentatives shards195_54.flatten 0x1 := by decide +kernel

theorem shardValue195_54_0 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 95335571392275498127994390858956800 := by
  decide +kernel

theorem shardValue195_54_1 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 3346426624383561829107781169971200 := by
  decide +kernel

theorem shardValue195_54_2 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 90658586635483495529042815647744000 := by
  decide +kernel

theorem shardValue195_54_3 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -4633051725301661036453382016204800 := by
  decide +kernel

theorem shardValue195_54_4 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 99684514168817766839035700178124800 := by
  decide +kernel

theorem shardValue195_54_5 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_54_5 0x1) (shortcutOrbit 128 autos54 coefficient54) = 21819788546171722703781089697792000 := by
  decide +kernel

end Erdos23Certificate90H8Core
