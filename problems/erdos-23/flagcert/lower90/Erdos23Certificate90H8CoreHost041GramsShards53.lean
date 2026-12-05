import Erdos23Certificate90H8CoreHost041Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags41_53_0 : List (RootTag 8) := [(0,[0, 5, 6]), (0,[0, 5, 7]), (0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4])]
def tags41_53_1 : List (RootTag 8) := [(0,[1, 2, 6]), (0,[1, 2, 7]), (0,[1, 3, 4]), (0,[1, 3, 6]), (0,[1, 3, 7])]
def tags41_53_2 : List (RootTag 8) := [(0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 6, 7]), (0,[2, 3, 4]), (0,[2, 3, 5])]
def tags41_53_3 : List (RootTag 8) := [(0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7])]
def tags41_53_4 : List (RootTag 8) := [(0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6])]
def tags41_53_5 : List (RootTag 8) := [(0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6])]
def tags41_53_6 : List (RootTag 8) := [(0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards41_53 : List (List (RootTag 8)) := [tags41_53_0, tags41_53_1, tags41_53_2, tags41_53_3, tags41_53_4, tags41_53_5, tags41_53_6]
theorem shardsOK41_53 : taggedRepresentatives tags41_3 0x0 =
    taggedRepresentatives shards41_53.flatten 0x0 := by decide +kernel

theorem shardValue41_53_0 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -5634442933578696647488083241420800 := by
  decide +kernel

theorem shardValue41_53_1 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 21724275850253097666814281906432000 := by
  decide +kernel

theorem shardValue41_53_2 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 6639707247368079958351308934041600 := by
  decide +kernel

theorem shardValue41_53_3 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 42254369861727779690568775952025600 := by
  decide +kernel

theorem shardValue41_53_4 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 6740071424064631792412363555942400 := by
  decide +kernel

theorem shardValue41_53_5 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = -1698844824166752357135943085568000 := by
  decide +kernel

theorem shardValue41_53_6 : orbitGramRoots 25 host41 3
    (taggedRepresentatives tags41_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = -3789235970537907012001762341427200 := by
  decide +kernel

end Erdos23Certificate90H8Core
