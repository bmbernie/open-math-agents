import Erdos23Certificate90H8CoreHost188Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags188_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[1, 3])]
def tags188_44_1 : List (RootTag 8) := [(1,[1, 5]), (1,[2, 4]), (1,[2, 5])]
def tags188_44_2 : List (RootTag 8) := [(1,[2, 6]), (1,[2, 7]), (1,[3, 4])]
def tags188_44_3 : List (RootTag 8) := [(1,[3, 6])]
def shards188_44 : List (List (RootTag 8)) := [tags188_44_0, tags188_44_1, tags188_44_2, tags188_44_3]
theorem shardsOK188_44 : taggedRepresentatives tags188_2 0x1 =
    taggedRepresentatives shards188_44.flatten 0x1 := by decide +kernel

theorem shardValue188_44_0 : orbitGramRoots 25 host188 2
    (taggedRepresentatives tags188_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 9435503867341769254131293999923200 := by
  decide +kernel

theorem shardValue188_44_1 : orbitGramRoots 25 host188 2
    (taggedRepresentatives tags188_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1955390487557081635411794513100800 := by
  decide +kernel

theorem shardValue188_44_2 : orbitGramRoots 25 host188 2
    (taggedRepresentatives tags188_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -42350916398056013805715647140659200 := by
  decide +kernel

theorem shardValue188_44_3 : orbitGramRoots 25 host188 2
    (taggedRepresentatives tags188_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4819469547891628560889813155840000 := by
  decide +kernel

end Erdos23Certificate90H8Core
