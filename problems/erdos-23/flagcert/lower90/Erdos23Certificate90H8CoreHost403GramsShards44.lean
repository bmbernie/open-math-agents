import Erdos23Certificate90H8CoreHost403Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags403_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags403_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[0, 7]), (1,[1, 3])]
def tags403_44_2 : List (RootTag 8) := [(1,[1, 4]), (1,[2, 3]), (1,[2, 4])]
def tags403_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[3, 6]), (1,[4, 5])]
def tags403_44_4 : List (RootTag 8) := [(1,[4, 6])]
def shards403_44 : List (List (RootTag 8)) := [tags403_44_0, tags403_44_1, tags403_44_2, tags403_44_3, tags403_44_4]
theorem shardsOK403_44 : taggedRepresentatives tags403_2 0x1 =
    taggedRepresentatives shards403_44.flatten 0x1 := by decide +kernel

theorem shardValue403_44_0 : orbitGramRoots 25 host403 2
    (taggedRepresentatives tags403_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -20608260096534544061595297792000000 := by
  decide +kernel

theorem shardValue403_44_1 : orbitGramRoots 25 host403 2
    (taggedRepresentatives tags403_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -48219274573619205444129841397760000 := by
  decide +kernel

theorem shardValue403_44_2 : orbitGramRoots 25 host403 2
    (taggedRepresentatives tags403_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 7464162593561013842382247565721600 := by
  decide +kernel

theorem shardValue403_44_3 : orbitGramRoots 25 host403 2
    (taggedRepresentatives tags403_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 7464162593561013842382247565721600 := by
  decide +kernel

theorem shardValue403_44_4 : orbitGramRoots 25 host403 2
    (taggedRepresentatives tags403_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2488054197853671280794082521907200 := by
  decide +kernel

end Erdos23Certificate90H8Core
