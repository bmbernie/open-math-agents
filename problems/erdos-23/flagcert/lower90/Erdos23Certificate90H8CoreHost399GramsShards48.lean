import Erdos23Certificate90H8CoreHost399Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags399_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags399_48_1 : List (RootTag 8) := [(3,[0, 1, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags399_48_2 : List (RootTag 8) := [(3,[0, 2, 7]), (3,[5, 0, 3]), (3,[5, 0, 4]), (3,[0, 5, 7]), (3,[7, 0, 6])]
def tags399_48_3 : List (RootTag 8) := [(3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2]), (3,[1, 3, 4]), (3,[3, 1, 5])]
def tags399_48_4 : List (RootTag 8) := [(3,[1, 3, 6]), (3,[4, 1, 5]), (3,[1, 4, 6]), (3,[6, 1, 7]), (3,[2, 3, 4])]
def tags399_48_5 : List (RootTag 8) := [(3,[3, 2, 5]), (3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6]), (3,[6, 2, 7])]
def tags399_48_6 : List (RootTag 8) := [(3,[5, 3, 4])]
def shards399_48 : List (List (RootTag 8)) := [tags399_48_0, tags399_48_1, tags399_48_2, tags399_48_3, tags399_48_4, tags399_48_5, tags399_48_6]
theorem shardsOK399_48 : taggedRepresentatives tags399_3 0x3 =
    taggedRepresentatives shards399_48.flatten 0x3 := by decide +kernel

theorem shardValue399_48_0 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 4695184548292502998717115915059200 := by
  decide +kernel

theorem shardValue399_48_1 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -39413763046308951487938865208371200 := by
  decide +kernel

theorem shardValue399_48_2 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -30063008770744647644949287080857600 := by
  decide +kernel

theorem shardValue399_48_3 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 4382180316338846146477838835148800 := by
  decide +kernel

theorem shardValue399_48_4 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 59310301809740990203981030113792000 := by
  decide +kernel

theorem shardValue399_48_5 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 63692482126079836350458868948940800 := by
  decide +kernel

theorem shardValue399_48_6 : orbitGramRoots 25 host399 3
    (taggedRepresentatives tags399_48_6 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 0 := by
  decide +kernel

end Erdos23Certificate90H8Core
