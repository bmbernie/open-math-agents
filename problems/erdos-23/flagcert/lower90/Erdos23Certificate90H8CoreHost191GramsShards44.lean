import Erdos23Certificate90H8CoreHost191Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags191_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags191_44_1 : List (RootTag 8) := [(1,[0, 7]), (1,[1, 3]), (1,[1, 5])]
def tags191_44_2 : List (RootTag 8) := [(1,[2, 4]), (1,[2, 5]), (1,[3, 4])]
def tags191_44_3 : List (RootTag 8) := [(1,[5, 6])]
def shards191_44 : List (List (RootTag 8)) := [tags191_44_0, tags191_44_1, tags191_44_2, tags191_44_3]
theorem shardsOK191_44 : taggedRepresentatives tags191_2 0x1 =
    taggedRepresentatives shards191_44.flatten 0x1 := by decide +kernel

theorem shardValue191_44_0 : orbitGramRoots 25 host191 2
    (taggedRepresentatives tags191_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 2145873552208953478651638226944000 := by
  decide +kernel

theorem shardValue191_44_1 : orbitGramRoots 25 host191 2
    (taggedRepresentatives tags191_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 15252677811309976955917330312396800 := by
  decide +kernel

theorem shardValue191_44_2 : orbitGramRoots 25 host191 2
    (taggedRepresentatives tags191_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -17059199986847907535141934633779200 := by
  decide +kernel

theorem shardValue191_44_3 : orbitGramRoots 25 host191 2
    (taggedRepresentatives tags191_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -3106480314142420311613763970662400 := by
  decide +kernel

end Erdos23Certificate90H8Core
