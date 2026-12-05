import Erdos23Certificate90H8CoreHost037Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags37_53_0 : List (RootTag 8) := [(0,[0, 6, 7]), (0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 7])]
def tags37_53_1 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 7]), (0,[1, 4, 5]), (0,[1, 4, 7])]
def tags37_53_2 : List (RootTag 8) := [(0,[1, 5, 7]), (0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7])]
def tags37_53_3 : List (RootTag 8) := [(0,[2, 4, 5]), (0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7])]
def tags37_53_4 : List (RootTag 8) := [(0,[2, 6, 7]), (0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6])]
def tags37_53_5 : List (RootTag 8) := [(0,[3, 5, 7]), (0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7])]
def tags37_53_6 : List (RootTag 8) := [(0,[5, 6, 7])]
def shards37_53 : List (List (RootTag 8)) := [tags37_53_0, tags37_53_1, tags37_53_2, tags37_53_3, tags37_53_4, tags37_53_5, tags37_53_6]
theorem shardsOK37_53 : taggedRepresentatives tags37_3 0x0 =
    taggedRepresentatives shards37_53.flatten 0x0 := by decide +kernel

theorem shardValue37_53_0 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = -6856001209280269307263958400614400 := by
  decide +kernel

theorem shardValue37_53_1 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 19178978404012071730716027995136000 := by
  decide +kernel

theorem shardValue37_53_2 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 15114897163858491531508233438720000 := by
  decide +kernel

theorem shardValue37_53_3 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 27570401826793149328996885708953600 := by
  decide +kernel

theorem shardValue37_53_4 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 16516222843327123902688220581324800 := by
  decide +kernel

theorem shardValue37_53_5 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 21113032703033000232287256181248000 := by
  decide +kernel

theorem shardValue37_53_6 : orbitGramRoots 25 host37 3
    (taggedRepresentatives tags37_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = -1557874292698878695441772157440000 := by
  decide +kernel

end Erdos23Certificate90H8Core
