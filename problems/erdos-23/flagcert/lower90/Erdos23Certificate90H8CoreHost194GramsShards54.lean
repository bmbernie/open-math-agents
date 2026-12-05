import Erdos23Certificate90H8CoreHost194Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags194_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 2, 3]), (1,[3, 4, 0]), (1,[0, 6, 3]), (1,[0, 7, 3])]
def tags194_54_1 : List (RootTag 8) := [(1,[0, 6, 4]), (1,[0, 7, 4]), (1,[1, 3, 2]), (1,[2, 4, 1]), (1,[1, 3, 6])]
def tags194_54_2 : List (RootTag 8) := [(1,[1, 3, 7]), (1,[1, 5, 4]), (1,[2, 5, 3]), (1,[2, 4, 6]), (1,[2, 4, 7])]
def tags194_54_3 : List (RootTag 8) := [(1,[3, 4, 5]), (1,[3, 4, 6]), (1,[3, 4, 7]), (1,[5, 6, 3]), (1,[5, 7, 3])]
def tags194_54_4 : List (RootTag 8) := [(1,[5, 6, 4]), (1,[5, 7, 4])]
def shards194_54 : List (List (RootTag 8)) := [tags194_54_0, tags194_54_1, tags194_54_2, tags194_54_3, tags194_54_4]
theorem shardsOK194_54 : taggedRepresentatives tags194_3 0x1 =
    taggedRepresentatives shards194_54.flatten 0x1 := by decide +kernel

theorem shardValue194_54_0 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 257391961302032649236438346144153600 := by
  decide +kernel

theorem shardValue194_54_1 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -42535627990132875622140444681830400 := by
  decide +kernel

theorem shardValue194_54_2 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 64071504428474755776823418467123200 := by
  decide +kernel

theorem shardValue194_54_3 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 247561219134568701694305989148672000 := by
  decide +kernel

theorem shardValue194_54_4 : orbitGramRoots 25 host194 3
    (taggedRepresentatives tags194_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 84364119719947970793821637800755200 := by
  decide +kernel

end Erdos23Certificate90H8Core
