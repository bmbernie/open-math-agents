import Erdos23Certificate90H8CoreHost387Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags387_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags387_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags387_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[3, 5])]
def tags387_44_3 : List (RootTag 8) := [(1,[3, 7]), (1,[4, 5])]
def shards387_44 : List (List (RootTag 8)) := [tags387_44_0, tags387_44_1, tags387_44_2, tags387_44_3]
theorem shardsOK387_44 : taggedRepresentatives tags387_2 0x1 =
    taggedRepresentatives shards387_44.flatten 0x1 := by decide +kernel

theorem shardValue387_44_0 : orbitGramRoots 25 host387 2
    (taggedRepresentatives tags387_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 7464162593561013842382247565721600 := by
  decide +kernel

theorem shardValue387_44_1 : orbitGramRoots 25 host387 2
    (taggedRepresentatives tags387_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 21412143776975127465853265264640000 := by
  decide +kernel

theorem shardValue387_44_2 : orbitGramRoots 25 host387 2
    (taggedRepresentatives tags387_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 15539974025937659116888766673715200 := by
  decide +kernel

theorem shardValue387_44_3 : orbitGramRoots 25 host387 2
    (taggedRepresentatives tags387_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18924089579121456185059182742732800 := by
  decide +kernel

end Erdos23Certificate90H8Core
