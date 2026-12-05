import Erdos23Certificate90H8CoreHost198Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags198_53_0 : List (RootTag 8) := [(0,[0, 3, 4]), (0,[0, 3, 5]), (0,[0, 3, 6]), (0,[0, 3, 7]), (0,[0, 4, 5])]
def tags198_53_1 : List (RootTag 8) := [(0,[0, 4, 6]), (0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7])]
def tags198_53_2 : List (RootTag 8) := [(0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 4, 5])]
def tags198_53_3 : List (RootTag 8) := [(0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7])]
def tags198_53_4 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7])]
def tags198_53_5 : List (RootTag 8) := [(0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags198_53_6 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags198_53_7 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards198_53 : List (List (RootTag 8)) := [tags198_53_0, tags198_53_1, tags198_53_2, tags198_53_3, tags198_53_4, tags198_53_5, tags198_53_6, tags198_53_7]
theorem shardsOK198_53 : taggedRepresentatives tags198_3 0x0 =
    taggedRepresentatives shards198_53.flatten 0x0 := by decide +kernel

theorem shardValue198_53_0 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 217128106332965603613552368680857600 := by
  decide +kernel

theorem shardValue198_53_1 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -15855826362579804339938706845184000 := by
  decide +kernel

theorem shardValue198_53_2 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 217128106332965603613552368680857600 := by
  decide +kernel

theorem shardValue198_53_3 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -15855826362579804339938706845184000 := by
  decide +kernel

theorem shardValue198_53_4 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -15855826362579804339938706845184000 := by
  decide +kernel

theorem shardValue198_53_5 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -15855826362579804339938706845184000 := by
  decide +kernel

theorem shardValue198_53_6 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = 4067945602488200028006422445772800 := by
  decide +kernel

theorem shardValue198_53_7 : orbitGramRoots 25 host198 3
    (taggedRepresentatives tags198_53_7 0x0) (shortcutOrbit 128 autos53 coefficient53) = 3470092049173373921327301727948800 := by
  decide +kernel

end Erdos23Certificate90H8Core
