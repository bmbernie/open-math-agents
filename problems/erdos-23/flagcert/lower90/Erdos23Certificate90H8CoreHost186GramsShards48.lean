import Erdos23Certificate90H8CoreHost186Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags186_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 7]), (3,[2, 0, 4])]
def tags186_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[2, 0, 6]), (3,[0, 2, 7]), (3,[5, 1, 2]), (3,[3, 1, 4])]
def tags186_48_2 : List (RootTag 8) := [(3,[1, 3, 5]), (3,[3, 1, 6]), (3,[4, 2, 3]), (3,[6, 2, 3]), (3,[2, 4, 5])]
def tags186_48_3 : List (RootTag 8) := [(3,[2, 4, 6]), (3,[2, 5, 6]), (3,[3, 4, 6])]
def shards186_48 : List (List (RootTag 8)) := [tags186_48_0, tags186_48_1, tags186_48_2, tags186_48_3]
theorem shardsOK186_48 : taggedRepresentatives tags186_3 0x3 =
    taggedRepresentatives shards186_48.flatten 0x3 := by decide +kernel

theorem shardValue186_48_0 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 4064392070512786653781817059891200 := by
  decide +kernel

theorem shardValue186_48_1 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 13833933576851483837813756095488000 := by
  decide +kernel

theorem shardValue186_48_2 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 29979965208023527450680463690137600 := by
  decide +kernel

theorem shardValue186_48_3 : orbitGramRoots 25 host186 3
    (taggedRepresentatives tags186_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -25139130412787770359780657356083200 := by
  decide +kernel

end Erdos23Certificate90H8Core
