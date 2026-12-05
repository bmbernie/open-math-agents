import Erdos23Certificate90H8CoreHost044Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags44_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags44_53_1 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 7]), (0,[1, 4, 7]), (0,[2, 3, 4]), (0,[2, 3, 5])]
def tags44_53_2 : List (RootTag 8) := [(0,[2, 3, 6]), (0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 5, 6]), (0,[3, 4, 5])]
def tags44_53_3 : List (RootTag 8) := [(0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7])]
def tags44_53_4 : List (RootTag 8) := [(0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards44_53 : List (List (RootTag 8)) := [tags44_53_0, tags44_53_1, tags44_53_2, tags44_53_3, tags44_53_4]
theorem shardsOK44_53 : taggedRepresentatives tags44_3 0x0 =
    taggedRepresentatives shards44_53.flatten 0x0 := by decide +kernel

theorem shardValue44_53_0 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 3765858521034907201871480071219200 := by
  decide +kernel

theorem shardValue44_53_1 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -50317396401372211641903058986854400 := by
  decide +kernel

theorem shardValue44_53_2 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -48698151800796637401229806759782400 := by
  decide +kernel

theorem shardValue44_53_3 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -61609712118201492381675788933376000 := by
  decide +kernel

theorem shardValue44_53_4 : orbitGramRoots 25 host44 3
    (taggedRepresentatives tags44_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -45540508870871981017529831284377600 := by
  decide +kernel

end Erdos23Certificate90H8Core
