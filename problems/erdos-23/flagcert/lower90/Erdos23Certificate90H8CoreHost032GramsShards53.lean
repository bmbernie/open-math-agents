import Erdos23Certificate90H8CoreHost032Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags32_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags32_53_1 : List (RootTag 8) := [(0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 5])]
def tags32_53_2 : List (RootTag 8) := [(0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 6]), (0,[1, 4, 7])]
def tags32_53_3 : List (RootTag 8) := [(0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5])]
def tags32_53_4 : List (RootTag 8) := [(0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7])]
def tags32_53_5 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6])]
def tags32_53_6 : List (RootTag 8) := [(0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6])]
def tags32_53_7 : List (RootTag 8) := [(0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards32_53 : List (List (RootTag 8)) := [tags32_53_0, tags32_53_1, tags32_53_2, tags32_53_3, tags32_53_4, tags32_53_5, tags32_53_6, tags32_53_7]
theorem shardsOK32_53 : taggedRepresentatives tags32_3 0x0 =
    taggedRepresentatives shards32_53.flatten 0x0 := by decide +kernel

theorem shardValue32_53_0 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 112644703130069336596452696744345600 := by
  decide +kernel

theorem shardValue32_53_1 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 186558897329935696719853222244198400 := by
  decide +kernel

theorem shardValue32_53_2 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 205241059488642095779221019051008000 := by
  decide +kernel

theorem shardValue32_53_3 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 9698704132536565865850054892953600 := by
  decide +kernel

theorem shardValue32_53_4 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 205241059488642095779221019051008000 := by
  decide +kernel

theorem shardValue32_53_5 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 28380866291242964925217851699763200 := by
  decide +kernel

theorem shardValue32_53_6 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = -30572531441223412026116537417318400 := by
  decide +kernel

theorem shardValue32_53_7 : orbitGramRoots 25 host32 3
    (taggedRepresentatives tags32_53_7 0x0) (shortcutOrbit 128 autos53 coefficient53) = -70867460077792146277004637169459200 := by
  decide +kernel

end Erdos23Certificate90H8Core
