import Erdos23Certificate90H8CoreHost386Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags386_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags386_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags386_44_2 : List (RootTag 8) := [(1,[1, 7]), (1,[2, 3]), (1,[2, 4])]
def tags386_44_3 : List (RootTag 8) := [(1,[3, 5]), (1,[4, 5])]
def shards386_44 : List (List (RootTag 8)) := [tags386_44_0, tags386_44_1, tags386_44_2, tags386_44_3]
theorem shardsOK386_44 : taggedRepresentatives tags386_2 0x1 =
    taggedRepresentatives shards386_44.flatten 0x1 := by decide +kernel

theorem shardValue386_44_0 : orbitGramRoots 25 host386 2
    (taggedRepresentatives tags386_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = -48824984779028502126909347443507200 := by
  decide +kernel

theorem shardValue386_44_1 : orbitGramRoots 25 host386 2
    (taggedRepresentatives tags386_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 10672264246783635450304768180224000 := by
  decide +kernel

theorem shardValue386_44_2 : orbitGramRoots 25 host386 2
    (taggedRepresentatives tags386_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 30322749892068655447980119821516800 := by
  decide +kernel

theorem shardValue386_44_3 : orbitGramRoots 25 host386 2
    (taggedRepresentatives tags386_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 20874132529268982020354584549785600 := by
  decide +kernel

end Erdos23Certificate90H8Core
