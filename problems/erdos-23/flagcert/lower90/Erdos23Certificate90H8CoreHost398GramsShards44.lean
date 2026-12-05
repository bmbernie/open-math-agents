import Erdos23Certificate90H8CoreHost398Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags398_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags398_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags398_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[2, 6])]
def tags398_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5]), (1,[6, 7])]
def shards398_44 : List (List (RootTag 8)) := [tags398_44_0, tags398_44_1, tags398_44_2, tags398_44_3]
theorem shardsOK398_44 : taggedRepresentatives tags398_2 0x1 =
    taggedRepresentatives shards398_44.flatten 0x1 := by decide +kernel

theorem shardValue398_44_0 : orbitGramRoots 25 host398 2
    (taggedRepresentatives tags398_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 11733622783836052721302428062515200 := by
  decide +kernel

theorem shardValue398_44_1 : orbitGramRoots 25 host398 2
    (taggedRepresentatives tags398_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1508434315912717428610600088371200 := by
  decide +kernel

theorem shardValue398_44_2 : orbitGramRoots 25 host398 2
    (taggedRepresentatives tags398_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1508434315912717428610600088371200 := by
  decide +kernel

theorem shardValue398_44_3 : orbitGramRoots 25 host398 2
    (taggedRepresentatives tags398_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 52984746640333776917445840897638400 := by
  decide +kernel

end Erdos23Certificate90H8Core
