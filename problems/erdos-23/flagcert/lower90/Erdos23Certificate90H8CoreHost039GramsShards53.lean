import Erdos23Certificate90H8CoreHost039Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags39_53_0 : List (RootTag 8) := [(0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 3, 4])]
def tags39_53_1 : List (RootTag 8) := [(0,[1, 3, 5]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 7]), (0,[1, 5, 7])]
def tags39_53_2 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 4, 5]), (0,[2, 4, 6])]
def tags39_53_3 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags39_53_4 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags39_53_5 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards39_53 : List (List (RootTag 8)) := [tags39_53_0, tags39_53_1, tags39_53_2, tags39_53_3, tags39_53_4, tags39_53_5]
theorem shardsOK39_53 : taggedRepresentatives tags39_3 0x0 =
    taggedRepresentatives shards39_53.flatten 0x0 := by decide +kernel

theorem shardValue39_53_0 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 29317969015416284475435036856012800 := by
  decide +kernel

theorem shardValue39_53_1 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 18940634938702633951415364510412800 := by
  decide +kernel

theorem shardValue39_53_2 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 19332596124298741449820247234611200 := by
  decide +kernel

theorem shardValue39_53_3 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -26454347158493231364924310914201600 := by
  decide +kernel

theorem shardValue39_53_4 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -30871645932558560448164097005107200 := by
  decide +kernel

theorem shardValue39_53_5 : orbitGramRoots 25 host39 3
    (taggedRepresentatives tags39_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 4542332702108436260329866363648000 := by
  decide +kernel

end Erdos23Certificate90H8Core
