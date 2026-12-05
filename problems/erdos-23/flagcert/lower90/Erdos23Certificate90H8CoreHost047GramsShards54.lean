import Erdos23Certificate90H8CoreHost047Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags47_54_0 : List (RootTag 8) := [(1,[0, 1, 6]), (1,[0, 1, 7]), (1,[0, 2, 5]), (1,[0, 2, 7]), (1,[0, 3, 5])]
def tags47_54_1 : List (RootTag 8) := [(1,[0, 3, 6]), (1,[0, 4, 5]), (1,[0, 4, 6]), (1,[0, 4, 7]), (1,[1, 5, 2])]
def tags47_54_2 : List (RootTag 8) := [(1,[2, 6, 1]), (1,[1, 5, 3]), (1,[3, 7, 1]), (1,[1, 5, 4]), (1,[1, 5, 6])]
def tags47_54_3 : List (RootTag 8) := [(1,[1, 5, 7]), (1,[2, 6, 3]), (1,[3, 7, 2]), (1,[2, 6, 4]), (1,[2, 6, 5])]
def tags47_54_4 : List (RootTag 8) := [(1,[2, 6, 7]), (1,[3, 7, 4]), (1,[3, 7, 5]), (1,[3, 7, 6])]
def shards47_54 : List (List (RootTag 8)) := [tags47_54_0, tags47_54_1, tags47_54_2, tags47_54_3, tags47_54_4]
theorem shardsOK47_54 : taggedRepresentatives tags47_3 0x1 =
    taggedRepresentatives shards47_54.flatten 0x1 := by decide +kernel

theorem shardValue47_54_0 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = -330135234833228257097536699441152000 := by
  decide +kernel

theorem shardValue47_54_1 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -83107595582459082080641915659878400 := by
  decide +kernel

theorem shardValue47_54_2 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 101332841147646949069439355165081600 := by
  decide +kernel

theorem shardValue47_54_3 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 65385990358061679204067976970240000 := by
  decide +kernel

theorem shardValue47_54_4 : orbitGramRoots 25 host47 3
    (taggedRepresentatives tags47_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -2005139325387046590104897957068800 := by
  decide +kernel

end Erdos23Certificate90H8Core
