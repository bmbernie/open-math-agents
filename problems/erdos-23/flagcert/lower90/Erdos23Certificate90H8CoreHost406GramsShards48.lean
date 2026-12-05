import Erdos23Certificate90H8CoreHost406Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags406_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 6])]
def tags406_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 6])]
def tags406_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[6, 0, 3]), (3,[7, 0, 3]), (3,[5, 0, 4])]
def tags406_48_3 : List (RootTag 8) := [(3,[6, 0, 4]), (3,[0, 5, 6]), (3,[0, 5, 7]), (3,[0, 6, 7]), (3,[3, 1, 2])]
def tags406_48_4 : List (RootTag 8) := [(3,[4, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[3, 1, 6]), (3,[3, 1, 7])]
def tags406_48_5 : List (RootTag 8) := [(3,[4, 1, 5]), (3,[4, 1, 6]), (3,[2, 3, 4]), (3,[3, 2, 5]), (3,[3, 2, 6])]
def tags406_48_6 : List (RootTag 8) := [(3,[3, 2, 7]), (3,[4, 2, 5]), (3,[4, 2, 6]), (3,[5, 3, 4]), (3,[6, 3, 4])]
def tags406_48_7 : List (RootTag 8) := [(3,[3, 5, 6]), (3,[3, 5, 7]), (3,[3, 6, 7]), (3,[4, 5, 6])]
def shards406_48 : List (List (RootTag 8)) := [tags406_48_0, tags406_48_1, tags406_48_2, tags406_48_3, tags406_48_4, tags406_48_5, tags406_48_6, tags406_48_7]
theorem shardsOK406_48 : taggedRepresentatives tags406_3 0x3 =
    taggedRepresentatives shards406_48.flatten 0x3 := by decide +kernel

theorem shardValue406_48_0 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 12689689942910601343664296753305600 := by
  decide +kernel

theorem shardValue406_48_1 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 10253538142963515224100529634304000 := by
  decide +kernel

theorem shardValue406_48_2 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 10253538142963515224100529634304000 := by
  decide +kernel

theorem shardValue406_48_3 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 7817386343016429104536762515302400 := by
  decide +kernel

theorem shardValue406_48_4 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 10253538142963515224100529634304000 := by
  decide +kernel

theorem shardValue406_48_5 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 12689689942910601343664296753305600 := by
  decide +kernel

theorem shardValue406_48_6 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 22943228085874116567764826387609600 := by
  decide +kernel

theorem shardValue406_48_7 : orbitGramRoots 25 host406 3
    (taggedRepresentatives tags406_48_7 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -4872303599894172239127534238003200 := by
  decide +kernel

end Erdos23Certificate90H8Core
