import Erdos23Certificate90H8CoreHost394Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags394_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags394_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags394_44_2 : List (RootTag 8) := [(1,[1, 7]), (1,[2, 3]), (1,[2, 4])]
def tags394_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[2, 7]), (1,[3, 5])]
def tags394_44_4 : List (RootTag 8) := [(1,[4, 5])]
def shards394_44 : List (List (RootTag 8)) := [tags394_44_0, tags394_44_1, tags394_44_2, tags394_44_3, tags394_44_4]
theorem shardsOK394_44 : taggedRepresentatives tags394_2 0x1 =
    taggedRepresentatives shards394_44.flatten 0x1 := by decide +kernel

theorem shardValue394_44_0 : orbitGramRoots 25 host394 2
    (taggedRepresentatives tags394_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2687437586733372950431096641945600 := by
  decide +kernel

theorem shardValue394_44_1 : orbitGramRoots 25 host394 2
    (taggedRepresentatives tags394_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -15942062504538330754405800090009600 := by
  decide +kernel

theorem shardValue394_44_2 : orbitGramRoots 25 host394 2
    (taggedRepresentatives tags394_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -15942062504538330754405800090009600 := by
  decide +kernel

theorem shardValue394_44_3 : orbitGramRoots 25 host394 2
    (taggedRepresentatives tags394_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6644957597259053663947898762035200 := by
  decide +kernel

theorem shardValue394_44_4 : orbitGramRoots 25 host394 2
    (taggedRepresentatives tags394_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = 11051402477622989757299101886054400 := by
  decide +kernel

end Erdos23Certificate90H8Core
