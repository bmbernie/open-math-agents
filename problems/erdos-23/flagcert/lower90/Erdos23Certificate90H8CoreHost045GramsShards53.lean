import Erdos23Certificate90H8CoreHost045Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags45_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 7])]
def tags45_53_1 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 7]), (0,[1, 4, 7]), (0,[2, 3, 4]), (0,[2, 3, 5])]
def tags45_53_2 : List (RootTag 8) := [(0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7])]
def tags45_53_3 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7])]
def tags45_53_4 : List (RootTag 8) := [(0,[3, 5, 6]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 6, 7])]
def shards45_53 : List (List (RootTag 8)) := [tags45_53_0, tags45_53_1, tags45_53_2, tags45_53_3, tags45_53_4]
theorem shardsOK45_53 : taggedRepresentatives tags45_3 0x0 =
    taggedRepresentatives shards45_53.flatten 0x0 := by decide +kernel

theorem shardValue45_53_0 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 6145172200865886730758698585241600 := by
  decide +kernel

theorem shardValue45_53_1 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 4623622325376683714003924425728000 := by
  decide +kernel

theorem shardValue45_53_2 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = -105121525675524616055154516693811200 := by
  decide +kernel

theorem shardValue45_53_3 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -57948126180676041976304872091443200 := by
  decide +kernel

theorem shardValue45_53_4 : orbitGramRoots 25 host45 3
    (taggedRepresentatives tags45_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 6900871966232936428391691791462400 := by
  decide +kernel

end Erdos23Certificate90H8Core
