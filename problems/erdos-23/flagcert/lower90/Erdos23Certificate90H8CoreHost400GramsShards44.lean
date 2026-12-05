import Erdos23Certificate90H8CoreHost400Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags400_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags400_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 4])]
def tags400_44_2 : List (RootTag 8) := [(1,[1, 6]), (1,[2, 3]), (1,[2, 4])]
def tags400_44_3 : List (RootTag 8) := [(1,[2, 6]), (1,[3, 5]), (1,[3, 7])]
def tags400_44_4 : List (RootTag 8) := [(1,[4, 5]), (1,[6, 7])]
def shards400_44 : List (List (RootTag 8)) := [tags400_44_0, tags400_44_1, tags400_44_2, tags400_44_3, tags400_44_4]
theorem shardsOK400_44 : taggedRepresentatives tags400_2 0x1 =
    taggedRepresentatives shards400_44.flatten 0x1 := by decide +kernel

theorem shardValue400_44_0 : orbitGramRoots 25 host400 2
    (taggedRepresentatives tags400_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -99812475894096172893245793524121600 := by
  decide +kernel

theorem shardValue400_44_1 : orbitGramRoots 25 host400 2
    (taggedRepresentatives tags400_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -49479056799154953337725845992243200 := by
  decide +kernel

theorem shardValue400_44_2 : orbitGramRoots 25 host400 2
    (taggedRepresentatives tags400_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -49479056799154953337725845992243200 := by
  decide +kernel

theorem shardValue400_44_3 : orbitGramRoots 25 host400 2
    (taggedRepresentatives tags400_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 854362295786266217794101539635200 := by
  decide +kernel

theorem shardValue400_44_4 : orbitGramRoots 25 host400 2
    (taggedRepresentatives tags400_44_4 0x1) (shortcutOrbit 32 autos44 coefficient44) = 21303968951992278580321354835558400 := by
  decide +kernel

end Erdos23Certificate90H8Core
