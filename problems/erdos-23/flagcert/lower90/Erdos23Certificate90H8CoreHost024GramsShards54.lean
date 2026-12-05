import Erdos23Certificate90H8CoreHost024Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags24_54_0 : List (RootTag 8) := [(1,[0, 1, 2]), (1,[0, 1, 3]), (1,[0, 1, 6]), (1,[0, 1, 7]), (1,[2, 3, 0])]
def tags24_54_1 : List (RootTag 8) := [(1,[0, 4, 2]), (1,[2, 6, 0]), (1,[0, 4, 3]), (1,[0, 4, 5]), (1,[0, 4, 6])]
def tags24_54_2 : List (RootTag 8) := [(1,[0, 4, 7]), (1,[2, 3, 1]), (1,[1, 5, 2]), (1,[2, 6, 1]), (1,[1, 5, 3])]
def tags24_54_3 : List (RootTag 8) := [(1,[1, 5, 4]), (1,[1, 5, 6]), (1,[1, 5, 7]), (1,[2, 3, 4]), (1,[2, 3, 5])]
def tags24_54_4 : List (RootTag 8) := [(1,[2, 3, 7]), (1,[2, 6, 4]), (1,[2, 6, 5]), (1,[2, 6, 7])]
def shards24_54 : List (List (RootTag 8)) := [tags24_54_0, tags24_54_1, tags24_54_2, tags24_54_3, tags24_54_4]
theorem shardsOK24_54 : taggedRepresentatives tags24_3 0x1 =
    taggedRepresentatives shards24_54.flatten 0x1 := by decide +kernel

theorem shardValue24_54_0 : orbitGramRoots 25 host24 3
    (taggedRepresentatives tags24_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 35894114128855042395584483185459200 := by
  decide +kernel

theorem shardValue24_54_1 : orbitGramRoots 25 host24 3
    (taggedRepresentatives tags24_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 82123681309881583787556682073702400 := by
  decide +kernel

theorem shardValue24_54_2 : orbitGramRoots 25 host24 3
    (taggedRepresentatives tags24_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 133561169791368380217598341537792000 := by
  decide +kernel

theorem shardValue24_54_3 : orbitGramRoots 25 host24 3
    (taggedRepresentatives tags24_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = -89348388154048329201292366268006400 := by
  decide +kernel

theorem shardValue24_54_4 : orbitGramRoots 25 host24 3
    (taggedRepresentatives tags24_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = -107313389466939034765097141787033600 := by
  decide +kernel

end Erdos23Certificate90H8Core
