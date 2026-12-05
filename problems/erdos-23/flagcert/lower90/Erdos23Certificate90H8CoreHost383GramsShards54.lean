import Erdos23Certificate90H8CoreHost383Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags383_54_0 : List (RootTag 8) := [(1,[0, 1, 6]), (1,[0, 1, 7]), (1,[0, 2, 6]), (1,[0, 2, 7]), (1,[0, 5, 6])]
def tags383_54_1 : List (RootTag 8) := [(1,[0, 5, 7]), (1,[6, 7, 0]), (1,[1, 3, 6]), (1,[1, 3, 7]), (1,[1, 4, 6])]
def tags383_54_2 : List (RootTag 8) := [(1,[1, 4, 7]), (1,[6, 7, 1]), (1,[2, 3, 6]), (1,[2, 3, 7]), (1,[2, 4, 6])]
def tags383_54_3 : List (RootTag 8) := [(1,[2, 4, 7]), (1,[6, 7, 2]), (1,[3, 5, 6]), (1,[3, 5, 7]), (1,[6, 7, 3])]
def tags383_54_4 : List (RootTag 8) := [(1,[4, 5, 6]), (1,[4, 5, 7]), (1,[6, 7, 4]), (1,[6, 7, 5])]
def shards383_54 : List (List (RootTag 8)) := [tags383_54_0, tags383_54_1, tags383_54_2, tags383_54_3, tags383_54_4]
theorem shardsOK383_54 : taggedRepresentatives tags383_3 0x1 =
    taggedRepresentatives shards383_54.flatten 0x1 := by decide +kernel

theorem shardValue383_54_0 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = -400196696900937744026376292810752000 := by
  decide +kernel

theorem shardValue383_54_1 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = -299860191436815406737099418130841600 := by
  decide +kernel

theorem shardValue383_54_2 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = -299860191436815406737099418130841600 := by
  decide +kernel

theorem shardValue383_54_3 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -199523685972693069447822543450931200 := by
  decide +kernel

theorem shardValue383_54_4 : orbitGramRoots 25 host383 3
    (taggedRepresentatives tags383_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -119484346592505520642547284888780800 := by
  decide +kernel

end Erdos23Certificate90H8Core
