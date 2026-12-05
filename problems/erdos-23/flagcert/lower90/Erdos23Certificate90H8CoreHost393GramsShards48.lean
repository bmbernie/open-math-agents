import Erdos23Certificate90H8CoreHost393Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags393_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[1, 0, 6])]
def tags393_48_1 : List (RootTag 8) := [(3,[1, 0, 7]), (3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[2, 0, 6])]
def tags393_48_2 : List (RootTag 8) := [(3,[5, 0, 3]), (3,[5, 0, 4]), (3,[3, 1, 2]), (3,[4, 1, 2]), (3,[6, 1, 2])]
def tags393_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[1, 3, 6]), (3,[1, 3, 7]), (3,[4, 1, 5])]
def tags393_48_4 : List (RootTag 8) := [(3,[1, 4, 6]), (3,[1, 4, 7]), (3,[1, 6, 7]), (3,[2, 3, 4]), (3,[3, 2, 5])]
def tags393_48_5 : List (RootTag 8) := [(3,[2, 3, 6]), (3,[4, 2, 5]), (3,[2, 4, 6]), (3,[5, 3, 4])]
def shards393_48 : List (List (RootTag 8)) := [tags393_48_0, tags393_48_1, tags393_48_2, tags393_48_3, tags393_48_4, tags393_48_5]
theorem shardsOK393_48 : taggedRepresentatives tags393_3 0x3 =
    taggedRepresentatives shards393_48.flatten 0x3 := by decide +kernel

theorem shardValue393_48_0 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 84154479369195116207267442937497600 := by
  decide +kernel

theorem shardValue393_48_1 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 22319374086355399408009089140428800 := by
  decide +kernel

theorem shardValue393_48_2 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 38522212518723144418052576420659200 := by
  decide +kernel

theorem shardValue393_48_3 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 168035828692454134227375426439372800 := by
  decide +kernel

theorem shardValue393_48_4 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 26276238776431732259532052829491200 := by
  decide +kernel

theorem shardValue393_48_5 : orbitGramRoots 25 host393 3
    (taggedRepresentatives tags393_48_5 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -5777040068913749915138133273753600 := by
  decide +kernel

end Erdos23Certificate90H8Core
