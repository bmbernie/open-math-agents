import Erdos23Certificate90H8CoreHost193Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags193_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags193_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags193_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[3, 4]), (1,[3, 7])]
def tags193_44_3 : List (RootTag 8) := [(1,[5, 6])]
def shards193_44 : List (List (RootTag 8)) := [tags193_44_0, tags193_44_1, tags193_44_2, tags193_44_3]
theorem shardsOK193_44 : taggedRepresentatives tags193_2 0x1 =
    taggedRepresentatives shards193_44.flatten 0x1 := by decide +kernel

theorem shardValue193_44_0 : orbitGramRoots 25 host193 2
    (taggedRepresentatives tags193_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18912295033656041375171253574041600 := by
  decide +kernel

theorem shardValue193_44_1 : orbitGramRoots 25 host193 2
    (taggedRepresentatives tags193_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 17734562009143861387330715266252800 := by
  decide +kernel

theorem shardValue193_44_2 : orbitGramRoots 25 host193 2
    (taggedRepresentatives tags193_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 34625468276065435697881548477235200 := by
  decide +kernel

theorem shardValue193_44_3 : orbitGramRoots 25 host193 2
    (taggedRepresentatives tags193_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2208775903449172884810663837696000 := by
  decide +kernel

end Erdos23Certificate90H8Core
