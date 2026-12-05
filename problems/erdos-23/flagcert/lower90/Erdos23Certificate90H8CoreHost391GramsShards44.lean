import Erdos23Certificate90H8CoreHost391Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags391_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags391_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags391_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[2, 6])]
def tags391_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5])]
def shards391_44 : List (List (RootTag 8)) := [tags391_44_0, tags391_44_1, tags391_44_2, tags391_44_3]
theorem shardsOK391_44 : taggedRepresentatives tags391_2 0x1 =
    taggedRepresentatives shards391_44.flatten 0x1 := by decide +kernel

theorem shardValue391_44_0 : orbitGramRoots 25 host391 2
    (taggedRepresentatives tags391_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 12089188651158339074363421941760000 := by
  decide +kernel

theorem shardValue391_44_1 : orbitGramRoots 25 host391 2
    (taggedRepresentatives tags391_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -1259702890298438609670119011123200 := by
  decide +kernel

theorem shardValue391_44_2 : orbitGramRoots 25 host391 2
    (taggedRepresentatives tags391_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -1259702890298438609670119011123200 := by
  decide +kernel

theorem shardValue391_44_3 : orbitGramRoots 25 host391 2
    (taggedRepresentatives tags391_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 21019951799704181397246390308044800 := by
  decide +kernel

end Erdos23Certificate90H8Core
