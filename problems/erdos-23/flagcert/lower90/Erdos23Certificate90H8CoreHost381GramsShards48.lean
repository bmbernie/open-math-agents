import Erdos23Certificate90H8CoreHost381Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags381_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 4]), (3,[0, 1, 5]), (3,[0, 1, 7])]
def tags381_48_1 : List (RootTag 8) := [(3,[2, 0, 3]), (3,[2, 0, 4]), (3,[0, 2, 5]), (3,[0, 2, 7]), (3,[5, 0, 3])]
def tags381_48_2 : List (RootTag 8) := [(3,[5, 0, 6]), (3,[0, 5, 7]), (3,[7, 0, 6]), (3,[3, 1, 2]), (3,[4, 1, 2])]
def tags381_48_3 : List (RootTag 8) := [(3,[1, 3, 4]), (3,[3, 1, 5]), (3,[4, 1, 6]), (3,[2, 3, 4]), (3,[3, 2, 5])]
def tags381_48_4 : List (RootTag 8) := [(3,[4, 2, 6]), (3,[5, 3, 6]), (3,[6, 4, 5]), (3,[6, 4, 7]), (3,[6, 5, 7])]
def shards381_48 : List (List (RootTag 8)) := [tags381_48_0, tags381_48_1, tags381_48_2, tags381_48_3, tags381_48_4]
theorem shardsOK381_48 : taggedRepresentatives tags381_3 0x3 =
    taggedRepresentatives shards381_48.flatten 0x3 := by decide +kernel

theorem shardValue381_48_0 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 40902488430341532263796579655680000 := by
  decide +kernel

theorem shardValue381_48_1 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 40481162441232268699129174884403200 := by
  decide +kernel

theorem shardValue381_48_2 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 45970504821909551251865061344102400 := by
  decide +kernel

theorem shardValue381_48_3 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 109859326496874241866815116233830400 := by
  decide +kernel

theorem shardValue381_48_4 : orbitGramRoots 25 host381 3
    (taggedRepresentatives tags381_48_4 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -4298118040144984044022841116108800 := by
  decide +kernel

end Erdos23Certificate90H8Core
