import Erdos23Certificate90H8CoreHost195Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags195_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 6])]
def tags195_44_1 : List (RootTag 8) := [(1,[1, 3]), (1,[1, 5]), (1,[2, 4])]
def tags195_44_2 : List (RootTag 8) := [(1,[2, 5]), (1,[3, 4]), (1,[5, 6])]
def tags195_44_3 : List (RootTag 8) := [(1,[6, 7])]
def shards195_44 : List (List (RootTag 8)) := [tags195_44_0, tags195_44_1, tags195_44_2, tags195_44_3]
theorem shardsOK195_44 : taggedRepresentatives tags195_2 0x1 =
    taggedRepresentatives shards195_44.flatten 0x1 := by decide +kernel

theorem shardValue195_44_0 : orbitGramRoots 25 host195 2
    (taggedRepresentatives tags195_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 31931874975171763054909851903590400 := by
  decide +kernel

theorem shardValue195_44_1 : orbitGramRoots 25 host195 2
    (taggedRepresentatives tags195_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 4725622685020629823581495892377600 := by
  decide +kernel

theorem shardValue195_44_2 : orbitGramRoots 25 host195 2
    (taggedRepresentatives tags195_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = -3620997816919874368145943596236800 := by
  decide +kernel

theorem shardValue195_44_3 : orbitGramRoots 25 host195 2
    (taggedRepresentatives tags195_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 29290433569346192979867066128793600 := by
  decide +kernel

end Erdos23Certificate90H8Core
