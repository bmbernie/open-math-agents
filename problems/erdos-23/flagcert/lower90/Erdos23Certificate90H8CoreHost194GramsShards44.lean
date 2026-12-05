import Erdos23Certificate90H8CoreHost194Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags194_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags194_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 5])]
def tags194_44_2 : List (RootTag 8) := [(1,[2, 4]), (1,[2, 5]), (1,[3, 4])]
def tags194_44_3 : List (RootTag 8) := [(1,[5, 6]), (1,[5, 7])]
def shards194_44 : List (List (RootTag 8)) := [tags194_44_0, tags194_44_1, tags194_44_2, tags194_44_3]
theorem shardsOK194_44 : taggedRepresentatives tags194_2 0x1 =
    taggedRepresentatives shards194_44.flatten 0x1 := by decide +kernel

theorem shardValue194_44_0 : orbitGramRoots 25 host194 2
    (taggedRepresentatives tags194_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2145873552208953478651638226944000 := by
  decide +kernel

theorem shardValue194_44_1 : orbitGramRoots 25 host194 2
    (taggedRepresentatives tags194_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = -2914859892814587304122665145139200 := by
  decide +kernel

theorem shardValue194_44_2 : orbitGramRoots 25 host194 2
    (taggedRepresentatives tags194_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -25328078941098772579266798973747200 := by
  decide +kernel

theorem shardValue194_44_3 : orbitGramRoots 25 host194 2
    (taggedRepresentatives tags194_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4911298142673457796214073068748800 := by
  decide +kernel

end Erdos23Certificate90H8Core
