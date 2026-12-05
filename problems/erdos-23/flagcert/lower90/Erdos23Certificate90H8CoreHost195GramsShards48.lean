import Erdos23Certificate90H8CoreHost195Tags
import Erdos23Certificate90H8CoreSym48Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags195_48_0 : List (RootTag 8) := [(3,[0, 1, 2]), (3,[1, 0, 3]), (3,[1, 0, 5]), (3,[0, 1, 6]), (3,[2, 0, 4])]
def tags195_48_1 : List (RootTag 8) := [(3,[2, 0, 5]), (3,[0, 2, 6]), (3,[6, 0, 5]), (3,[6, 0, 7]), (3,[5, 1, 2])]
def tags195_48_2 : List (RootTag 8) := [(3,[3, 1, 4]), (3,[1, 3, 5]), (3,[5, 1, 6]), (3,[4, 2, 3]), (3,[2, 4, 5])]
def tags195_48_3 : List (RootTag 8) := [(3,[5, 2, 6]), (3,[6, 5, 7])]
def shards195_48 : List (List (RootTag 8)) := [tags195_48_0, tags195_48_1, tags195_48_2, tags195_48_3]
theorem shardsOK195_48 : taggedRepresentatives tags195_3 0x3 =
    taggedRepresentatives shards195_48.flatten 0x3 := by decide +kernel

theorem shardValue195_48_0 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_48_0 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 51672498895753636576608942299136000 := by
  decide +kernel

theorem shardValue195_48_1 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_48_1 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 90775805574732886770713572766976000 := by
  decide +kernel

theorem shardValue195_48_2 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_48_2 0x3) (shortcutOrbit 128 autos48 packCoeff48) = -23887894674558665297305232777318400 := by
  decide +kernel

theorem shardValue195_48_3 : orbitGramRoots 25 host195 3
    (taggedRepresentatives tags195_48_3 0x3) (shortcutOrbit 128 autos48 packCoeff48) = 48236406343824104935404714558720000 := by
  decide +kernel

end Erdos23Certificate90H8Core
