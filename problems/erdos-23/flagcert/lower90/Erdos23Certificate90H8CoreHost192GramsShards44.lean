import Erdos23Certificate90H8CoreHost192Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags192_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags192_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[1, 7])]
def tags192_44_2 : List (RootTag 8) := [(1,[2, 4]), (1,[2, 5]), (1,[3, 4])]
def tags192_44_3 : List (RootTag 8) := [(1,[5, 6])]
def shards192_44 : List (List (RootTag 8)) := [tags192_44_0, tags192_44_1, tags192_44_2, tags192_44_3]
theorem shardsOK192_44 : taggedRepresentatives tags192_2 0x1 =
    taggedRepresentatives shards192_44.flatten 0x1 := by decide +kernel

theorem shardValue192_44_0 : orbitGramRoots 25 host192 2
    (taggedRepresentatives tags192_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 10817444852023808882227819216896000 := by
  decide +kernel

theorem shardValue192_44_1 : orbitGramRoots 25 host192 2
    (taggedRepresentatives tags192_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 7335332481579676227470097211392000 := by
  decide +kernel

theorem shardValue192_44_2 : orbitGramRoots 25 host192 2
    (taggedRepresentatives tags192_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -18267242488175299974134022306201600 := by
  decide +kernel

theorem shardValue192_44_3 : orbitGramRoots 25 host192 2
    (taggedRepresentatives tags192_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2113431401841529699278736824729600 := by
  decide +kernel

end Erdos23Certificate90H8Core
