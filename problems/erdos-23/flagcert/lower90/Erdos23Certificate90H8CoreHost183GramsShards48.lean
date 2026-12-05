import Erdos23Certificate90H8CoreHost183Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags183_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[2, 0, 4])]
def tags183_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 3]), (3,[6, 0, 7]), (3,[5, 1, 2])]
def tags183_48_2 : List (RootTag 8) := [(3,[3, 1, 4]), (3,[1, 3, 5]), (3,[3, 1, 6]), (3,[5, 1, 7]), (3,[4, 2, 3])]
def tags183_48_3 : List (RootTag 8) := [(3,[2, 4, 5]), (3,[4, 2, 7]), (3,[5, 2, 7]), (3,[3, 4, 6]), (3,[4, 3, 7])]
def tags183_48_4 : List (RootTag 8) := [(3,[6, 3, 7]), (3,[7, 4, 5]), (3,[7, 4, 6]), (3,[7, 5, 6])]
def shards183_48 : List (List (RootTag 8)) := [tags183_48_0, tags183_48_1, tags183_48_2, tags183_48_3, tags183_48_4]
theorem shardsOK183_48 : taggedRepresentatives tags183_3 0x3 =
    taggedRepresentatives shards183_48.flatten 0x3 := by decide +kernel

theorem shardValue183_48_0 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 109588562401494326827295044029542400 := by
  decide +kernel

theorem shardValue183_48_1 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 80737929326428498049913745254604800 := by
  decide +kernel

theorem shardValue183_48_2 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 23036663176296840495151147704729600 := by
  decide +kernel

theorem shardValue183_48_3 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 138439195476560155604676342804480000 := by
  decide +kernel

theorem shardValue183_48_4 : orbitGramRoots 25 host183 3
    (taggedRepresentatives tags183_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 81900723306182295706359775468646400 := by
  decide +kernel

end Erdos23Certificate90H8Core
