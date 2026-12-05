import Erdos23Certificate90H8CoreHost402Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags402_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags402_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags402_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[3, 5])]
def tags402_44_3 : List (RootTag 8) := [(1,[3, 6]), (1,[4, 5]), (1,[4, 6])]
def shards402_44 : List (List (RootTag 8)) := [tags402_44_0, tags402_44_1, tags402_44_2, tags402_44_3]
theorem shardsOK402_44 : taggedRepresentatives tags402_2 0x1 =
    taggedRepresentatives shards402_44.flatten 0x1 := by decide +kernel

theorem shardValue402_44_0 : orbitGramRoots 25 host402 2
    (taggedRepresentatives tags402_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2368819126959372563610340181606400 := by
  decide +kernel

theorem shardValue402_44_1 : orbitGramRoots 25 host402 2
    (taggedRepresentatives tags402_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2368819126959372563610340181606400 := by
  decide +kernel

theorem shardValue402_44_2 : orbitGramRoots 25 host402 2
    (taggedRepresentatives tags402_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2368819126959372563610340181606400 := by
  decide +kernel

theorem shardValue402_44_3 : orbitGramRoots 25 host402 2
    (taggedRepresentatives tags402_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2368819126959372563610340181606400 := by
  decide +kernel

end Erdos23Certificate90H8Core
