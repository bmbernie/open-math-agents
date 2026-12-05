import Erdos23Certificate90H8CoreHost393Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags393_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags393_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags393_44_2 : List (RootTag 8) := [(1,[1, 7]), (1,[2, 3]), (1,[2, 4])]
def tags393_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[4, 5])]
def shards393_44 : List (List (RootTag 8)) := [tags393_44_0, tags393_44_1, tags393_44_2, tags393_44_3]
theorem shardsOK393_44 : taggedRepresentatives tags393_2 0x1 =
    taggedRepresentatives shards393_44.flatten 0x1 := by decide +kernel

theorem shardValue393_44_0 : orbitGramRoots 25 host393 2
    (taggedRepresentatives tags393_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6394568378203186696948007677132800 := by
  decide +kernel

theorem shardValue393_44_1 : orbitGramRoots 25 host393 2
    (taggedRepresentatives tags393_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -15942062504538330754405800090009600 := by
  decide +kernel

theorem shardValue393_44_2 : orbitGramRoots 25 host393 2
    (taggedRepresentatives tags393_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -38200197034743620282953891681075200 := by
  decide +kernel

theorem shardValue393_44_3 : orbitGramRoots 25 host393 2
    (taggedRepresentatives tags393_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 19257247834702087065236990971084800 := by
  decide +kernel

end Erdos23Certificate90H8Core
