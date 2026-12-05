import Erdos23Certificate90H8CoreHost190Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags190_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags190_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags190_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[3, 4]), (1,[5, 6])]
def shards190_44 : List (List (RootTag 8)) := [tags190_44_0, tags190_44_1, tags190_44_2]
theorem shardsOK190_44 : taggedRepresentatives tags190_2 0x1 =
    taggedRepresentatives shards190_44.flatten 0x1 := by decide +kernel

theorem shardValue190_44_0 : orbitGramRoots 25 host190 2
    (taggedRepresentatives tags190_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 18773136086576260848898733663846400 := by
  decide +kernel

theorem shardValue190_44_1 : orbitGramRoots 25 host190 2
    (taggedRepresentatives tags190_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 4532574007562623440631569506304000 := by
  decide +kernel

theorem shardValue190_44_2 : orbitGramRoots 25 host190 2
    (taggedRepresentatives tags190_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -16586688028057370191207135449907200 := by
  decide +kernel

end Erdos23Certificate90H8Core
