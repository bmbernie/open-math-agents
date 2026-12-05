import Erdos23Certificate90H8CoreHost395Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags395_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags395_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 4])]
def tags395_44_2 : List (RootTag 8) := [(1,[1, 6]), (1,[2, 3]), (1,[2, 4])]
def tags395_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[3, 7])]
def tags395_44_4 : List (RootTag 8) := [(1,[4, 5])]
def shards395_44 : List (List (RootTag 8)) := [tags395_44_0, tags395_44_1, tags395_44_2, tags395_44_3, tags395_44_4]
theorem shardsOK395_44 : taggedRepresentatives tags395_2 0x1 =
    taggedRepresentatives shards395_44.flatten 0x1 := by decide +kernel

theorem shardValue395_44_0 : orbitGramRoots 25 host395 2
    (taggedRepresentatives tags395_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -99653712865274403548483792987750400 := by
  decide +kernel

theorem shardValue395_44_1 : orbitGramRoots 25 host395 2
    (taggedRepresentatives tags395_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -52858661744874126671194993503436800 := by
  decide +kernel

theorem shardValue395_44_2 : orbitGramRoots 25 host395 2
    (taggedRepresentatives tags395_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -52858661744874126671194993503436800 := by
  decide +kernel

theorem shardValue395_44_3 : orbitGramRoots 25 host395 2
    (taggedRepresentatives tags395_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -6063610624473849793906194019123200 := by
  decide +kernel

theorem shardValue395_44_4 : orbitGramRoots 25 host395 2
    (taggedRepresentatives tags395_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = 10651984475996139290160677417779200 := by
  decide +kernel

end Erdos23Certificate90H8Core
