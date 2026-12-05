import Erdos23Certificate90H8CoreHost187Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags187_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[1, 3])]
def tags187_44_1 : List (RootTag 8) := [(1,[1, 5]), (1,[1, 7]), (1,[2, 4])]
def tags187_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[2, 6]), (1,[3, 4])]
def tags187_44_3 : List (RootTag 8) := [(1,[3, 6])]
def shards187_44 : List (List (RootTag 8)) := [tags187_44_0, tags187_44_1, tags187_44_2, tags187_44_3]
theorem shardsOK187_44 : taggedRepresentatives tags187_2 0x1 =
    taggedRepresentatives shards187_44.flatten 0x1 := by decide +kernel

theorem shardValue187_44_0 : orbitGramRoots 25 host187 2
    (taggedRepresentatives tags187_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1458196407012099070481568089702400 := by
  decide +kernel

theorem shardValue187_44_1 : orbitGramRoots 25 host187 2
    (taggedRepresentatives tags187_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 3564380833253048604279672166809600 := by
  decide +kernel

theorem shardValue187_44_2 : orbitGramRoots 25 host187 2
    (taggedRepresentatives tags187_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -6997054163753602499586182332416000 := by
  decide +kernel

theorem shardValue187_44_3 : orbitGramRoots 25 host187 2
    (taggedRepresentatives tags187_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = -4026129636404163182123998244044800 := by
  decide +kernel

end Erdos23Certificate90H8Core
