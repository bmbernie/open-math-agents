import Erdos23Certificate90H8CoreHost034Tags
import Erdos23Certificate90H8CoreSym53Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags34_53_0 : List (RootTag 8) := [(0,[1, 2, 3]), (0,[1, 2, 4]), (0,[1, 2, 5]), (0,[1, 2, 6]), (0,[1, 2, 7])]
def tags34_53_1 : List (RootTag 8) := [(0,[1, 3, 4]), (0,[1, 3, 5]), (0,[1, 3, 6]), (0,[1, 3, 7]), (0,[1, 4, 5])]
def tags34_53_2 : List (RootTag 8) := [(0,[1, 4, 6]), (0,[1, 4, 7]), (0,[1, 5, 6]), (0,[1, 5, 7]), (0,[1, 6, 7])]
def tags34_53_3 : List (RootTag 8) := [(0,[2, 3, 4]), (0,[2, 3, 5]), (0,[2, 3, 6]), (0,[2, 3, 7]), (0,[2, 4, 5])]
def tags34_53_4 : List (RootTag 8) := [(0,[2, 4, 6]), (0,[2, 4, 7]), (0,[2, 5, 6]), (0,[2, 5, 7]), (0,[2, 6, 7])]
def tags34_53_5 : List (RootTag 8) := [(0,[3, 4, 5]), (0,[3, 4, 6]), (0,[3, 4, 7]), (0,[3, 5, 6]), (0,[3, 5, 7])]
def tags34_53_6 : List (RootTag 8) := [(0,[3, 6, 7]), (0,[4, 5, 6]), (0,[4, 5, 7]), (0,[4, 6, 7]), (0,[5, 6, 7])]
def shards34_53 : List (List (RootTag 8)) := [tags34_53_0, tags34_53_1, tags34_53_2, tags34_53_3, tags34_53_4, tags34_53_5, tags34_53_6]
theorem shardsOK34_53 : taggedRepresentatives tags34_3 0x0 =
    taggedRepresentatives shards34_53.flatten 0x0 := by decide +kernel

theorem shardValue34_53_0 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_0 0x0) (shortcutOrbit 128 autos53 coefficient53) = 16509848663800882487749006191513600 := by
  decide +kernel

theorem shardValue34_53_1 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_1 0x0) (shortcutOrbit 128 autos53 coefficient53) = 16509848663800882487749006191513600 := by
  decide +kernel

theorem shardValue34_53_2 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_2 0x0) (shortcutOrbit 128 autos53 coefficient53) = 98906697032207240361665825914060800 := by
  decide +kernel

theorem shardValue34_53_3 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_3 0x0) (shortcutOrbit 128 autos53 coefficient53) = 16509848663800882487749006191513600 := by
  decide +kernel

theorem shardValue34_53_4 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_4 0x0) (shortcutOrbit 128 autos53 coefficient53) = 98906697032207240361665825914060800 := by
  decide +kernel

theorem shardValue34_53_5 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_5 0x0) (shortcutOrbit 128 autos53 coefficient53) = 57708272848004061424707416052787200 := by
  decide +kernel

theorem shardValue34_53_6 : orbitGramRoots 25 host34 3
    (taggedRepresentatives tags34_53_6 0x0) (shortcutOrbit 128 autos53 coefficient53) = 140105121216410419298624235775334400 := by
  decide +kernel

end Erdos23Certificate90H8Core
