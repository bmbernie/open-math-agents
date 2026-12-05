import Erdos23Certificate90H8CoreHost397Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags397_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags397_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 4]), (1,[1, 6])]
def tags397_44_2 : List (RootTag 8) := [(1,[1, 7]), (1,[2, 3]), (1,[2, 4])]
def tags397_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[4, 5])]
def tags397_44_4 : List (RootTag 8) := [(1,[5, 7])]
def shards397_44 : List (List (RootTag 8)) := [tags397_44_0, tags397_44_1, tags397_44_2, tags397_44_3, tags397_44_4]
theorem shardsOK397_44 : taggedRepresentatives tags397_2 0x1 =
    taggedRepresentatives shards397_44.flatten 0x1 := by decide +kernel

theorem shardValue397_44_0 : orbitGramRoots 25 host397 2
    (taggedRepresentatives tags397_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1522603912769629225339500439142400 := by
  decide +kernel

theorem shardValue397_44_1 : orbitGramRoots 25 host397 2
    (taggedRepresentatives tags397_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -17967546336802103452738018492416000 := by
  decide +kernel

theorem shardValue397_44_2 : orbitGramRoots 25 host397 2
    (taggedRepresentatives tags397_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 4163317672502069834196779738726400 := by
  decide +kernel

theorem shardValue397_44_3 : orbitGramRoots 25 host397 2
    (taggedRepresentatives tags397_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 6097403354594504104403541835776000 := by
  decide +kernel

theorem shardValue397_44_4 : orbitGramRoots 25 host397 2
    (taggedRepresentatives tags397_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2294620590353306474801057867366400 := by
  decide +kernel

end Erdos23Certificate90H8Core
