import Erdos23Certificate90H8CoreHost030Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags30_53_0 : List (RootTag 8) := [(0,[0, 3, 4]), (0,[0, 3, 5]), (0,[0, 3, 6]), (0,[0, 3, 7]), (0,[0, 4, 5])]
def tags30_53_1 : List (RootTag 8) := [(0,[0, 4, 6]), (0,[0, 4, 7]), (0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7])]
def tags30_53_2 : List (RootTag 8) := [(0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7])]
def tags30_53_3 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5])]
def tags30_53_4 : List (RootTag 8) := [(0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7])]
def tags30_53_5 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5])]
def tags30_53_6 : List (RootTag 8) := [(0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7])]
def tags30_53_7 : List (RootTag 8) := [(0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7])]
def tags30_53_8 : List (RootTag 8) := [(0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards30_53 : List (List (RootTag 8)) := [tags30_53_0, tags30_53_1, tags30_53_2, tags30_53_3, tags30_53_4, tags30_53_5, tags30_53_6, tags30_53_7, tags30_53_8]
theorem shardsOK30_53 : taggedRepresentatives tags30_3 0x0 =
    taggedRepresentatives shards30_53.flatten 0x0 := by decide +kernel

theorem shardValue30_53_0 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -25459628467743458102194086150144000 := by
  decide +kernel

theorem shardValue30_53_1 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = -25459628467743458102194086150144000 := by
  decide +kernel

theorem shardValue30_53_2 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 229909738564874207235966316927488000 := by
  decide +kernel

theorem shardValue30_53_3 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = -45580734213169312002546300821760000 := by
  decide +kernel

theorem shardValue30_53_4 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = -45580734213169312002546300821760000 := by
  decide +kernel

theorem shardValue30_53_5 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -45580734213169312002546300821760000 := by
  decide +kernel

theorem shardValue30_53_6 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = -45580734213169312002546300821760000 := by
  decide +kernel

theorem shardValue30_53_7 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_7 0x0) (shortcutOrbit 128 autos53 coefficient53) = -65074172040506434178351642323968000 := by
  decide +kernel

theorem shardValue30_53_8 : orbitGramRoots 25 host30 3
    (taggedRepresentatives tags30_53_8 0x0) (shortcutOrbit 128 autos53 coefficient53) = -65074172040506434178351642323968000 := by
  decide +kernel

end Erdos23Certificate90H8Core
