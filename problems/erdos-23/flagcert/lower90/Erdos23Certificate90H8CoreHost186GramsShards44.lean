import Erdos23Certificate90H8CoreHost186Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags186_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 7])]
def tags186_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags186_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[2, 6]), (1,[3, 4])]
def tags186_44_3 : List (RootTag 8) := [(1,[3, 6])]
def shards186_44 : List (List (RootTag 8)) := [tags186_44_0, tags186_44_1, tags186_44_2, tags186_44_3]
theorem shardsOK186_44 : taggedRepresentatives tags186_2 0x1 =
    taggedRepresentatives shards186_44.flatten 0x1 := by decide +kernel

theorem shardValue186_44_0 : orbitGramRoots 25 host186 2
    (taggedRepresentatives tags186_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 43559491274020565664132871544832000 := by
  decide +kernel

theorem shardValue186_44_1 : orbitGramRoots 25 host186 2
    (taggedRepresentatives tags186_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 4955400769722482869604799499468800 := by
  decide +kernel

theorem shardValue186_44_2 : orbitGramRoots 25 host186 2
    (taggedRepresentatives tags186_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -8152798110096786918715479829708800 := by
  decide +kernel

theorem shardValue186_44_3 : orbitGramRoots 25 host186 2
    (taggedRepresentatives tags186_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -3940785042037754965855209426124800 := by
  decide +kernel

end Erdos23Certificate90H8Core
