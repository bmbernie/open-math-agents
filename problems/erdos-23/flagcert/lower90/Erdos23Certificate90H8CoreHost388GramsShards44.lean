import Erdos23Certificate90H8CoreHost388Tags
import Erdos23Certificate90H8CoreSym44Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags388_44_0 : List (RootTag 8) := [(1,[0, 1]), (1,[0, 2]), (1,[0, 5])]
def tags388_44_1 : List (RootTag 8) := [(1,[0, 6]), (1,[1, 3]), (1,[1, 4])]
def tags388_44_2 : List (RootTag 8) := [(1,[2, 3]), (1,[2, 4]), (1,[3, 5])]
def tags388_44_3 : List (RootTag 8) := [(1,[4, 5]), (1,[6, 7])]
def shards388_44 : List (List (RootTag 8)) := [tags388_44_0, tags388_44_1, tags388_44_2, tags388_44_3]
theorem shardsOK388_44 : taggedRepresentatives tags388_2 0x1 =
    taggedRepresentatives shards388_44.flatten 0x1 := by decide +kernel

theorem shardValue388_44_0 : orbitGramRoots 25 host388 2
    (taggedRepresentatives tags388_44_0 0x1) (shortcutOrbit 32 autos44 coefficient44) = 1835470325975943034018849362739200 := by
  decide +kernel

theorem shardValue388_44_1 : orbitGramRoots 25 host388 2
    (taggedRepresentatives tags388_44_1 0x1) (shortcutOrbit 32 autos44 coefficient44) = 17168186475462387757659915032985600 := by
  decide +kernel

theorem shardValue388_44_2 : orbitGramRoots 25 host388 2
    (taggedRepresentatives tags388_44_2 0x1) (shortcutOrbit 32 autos44 coefficient44) = 30922251809923192199367061698969600 := by
  decide +kernel

theorem shardValue388_44_3 : orbitGramRoots 25 host388 2
    (taggedRepresentatives tags388_44_3 0x1) (shortcutOrbit 32 autos44 coefficient44) = 14088610027934141241601325629440000 := by
  decide +kernel

end Erdos23Certificate90H8Core
