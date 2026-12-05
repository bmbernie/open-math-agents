import Erdos23Certificate90H8CoreHost189Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags189_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 7])]
def tags189_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags189_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[2, 6]), (1,[3, 4])]
def tags189_44_3 : List (RootTag 8) := [(1,[3, 6]), (1,[5, 7])]
def shards189_44 : List (List (RootTag 8)) := [tags189_44_0, tags189_44_1, tags189_44_2, tags189_44_3]
theorem shardsOK189_44 : taggedRepresentatives tags189_2 0x1 =
    taggedRepresentatives shards189_44.flatten 0x1 := by decide +kernel

theorem shardValue189_44_0 : orbitGramRoots 25 host189 2
    (taggedRepresentatives tags189_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 10769310913022759316085593985843200 := by
  decide +kernel

theorem shardValue189_44_1 : orbitGramRoots 25 host189 2
    (taggedRepresentatives tags189_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 19452806941732520553420340484505600 := by
  decide +kernel

theorem shardValue189_44_2 : orbitGramRoots 25 host189 2
    (taggedRepresentatives tags189_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4280134903034418089401110213427200 := by
  decide +kernel

theorem shardValue189_44_3 : orbitGramRoots 25 host189 2
    (taggedRepresentatives tags189_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -6054216443879284665133946250854400 := by
  decide +kernel

end Erdos23Certificate90H8Core
