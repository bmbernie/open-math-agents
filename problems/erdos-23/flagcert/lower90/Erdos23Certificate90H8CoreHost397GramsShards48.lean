import Erdos23Certificate90H8CoreHost397Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags397_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags397_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags397_48_2 : List (RootTag 8) := [(3,[5, 0, 3]), (3,[5, 0, 4]), (3,[5, 0, 7]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags397_48_3 : List (RootTag 8) := [(3,[6, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6]), (3,[1, 3, 7])]
def tags397_48_4 : List (RootTag 8) := [(3,[4, 1, 5]), (3,[1, 4, 6]), (3,[1, 4, 7]), (3,[7, 1, 5]), (3,[1, 6, 7])]
def tags397_48_5 : List (RootTag 8) := [(3,[2, 3, 4]), (3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6])]
def tags397_48_6 : List (RootTag 8) := [(3,[5, 3, 4]), (3,[5, 3, 7]), (3,[5, 4, 7])]
def shards397_48 : List (List (RootTag 8)) := [tags397_48_0, tags397_48_1, tags397_48_2, tags397_48_3, tags397_48_4, tags397_48_5, tags397_48_6]
theorem shardsOK397_48 : taggedRepresentatives tags397_3 0x3 =
    taggedRepresentatives shards397_48.flatten 0x3 := by decide +kernel

theorem shardValue397_48_0 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 22943228085874116567764826387609600 := by
  decide +kernel

theorem shardValue397_48_1 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -53810704024992345459506384641996800 := by
  decide +kernel

theorem shardValue397_48_2 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 23870394795347140801553033259110400 := by
  decide +kernel

theorem shardValue397_48_3 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 26695090084471051532853814074316800 := by
  decide +kernel

theorem shardValue397_48_4 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 1981643057804885085645982117632000 := by
  decide +kernel

theorem shardValue397_48_5 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -102749104450090518679885235045990400 := by
  decide +kernel

theorem shardValue397_48_6 : orbitGramRoots 25 host397 3
    (taggedRepresentatives tags397_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -3017970180948123771551120495001600 := by
  decide +kernel

end Erdos23Certificate90H8Core
