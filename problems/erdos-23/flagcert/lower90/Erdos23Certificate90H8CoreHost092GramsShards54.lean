import Erdos23Certificate90H8CoreHost092Tags
import Erdos23Certificate90H8CoreSym54Data

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def tags92_54_0 : List (RootTag 8) := [(1,[0, 1, 4]), (1,[0, 1, 5]), (1,[0, 1, 7]), (1,[0, 2, 3]), (1,[0, 2, 5])]
def tags92_54_1 : List (RootTag 8) := [(1,[0, 2, 7]), (1,[3, 5, 0]), (1,[4, 5, 0]), (1,[1, 3, 2]), (1,[2, 4, 1])]
def tags92_54_2 : List (RootTag 8) := [(1,[1, 3, 4]), (1,[1, 3, 7]), (1,[4, 5, 1]), (1,[1, 6, 4]), (1,[1, 6, 5])]
def tags92_54_3 : List (RootTag 8) := [(1,[1, 6, 7]), (1,[2, 4, 3]), (1,[3, 5, 2]), (1,[2, 6, 3]), (1,[2, 4, 7])]
def tags92_54_4 : List (RootTag 8) := [(1,[2, 6, 5]), (1,[2, 6, 7]), (1,[3, 5, 6]), (1,[3, 5, 7]), (1,[4, 5, 6])]
def tags92_54_5 : List (RootTag 8) := [(1,[4, 5, 7])]
def shards92_54 : List (List (RootTag 8)) := [tags92_54_0, tags92_54_1, tags92_54_2, tags92_54_3, tags92_54_4, tags92_54_5]
theorem shardsOK92_54 : taggedRepresentatives tags92_3 0x1 =
    taggedRepresentatives shards92_54.flatten 0x1 := by decide +kernel

theorem shardValue92_54_0 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_0 0x1) (shortcutOrbit 128 autos54 coefficient54) = 39681126939846882929058672043622400 := by
  decide +kernel

theorem shardValue92_54_1 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_1 0x1) (shortcutOrbit 128 autos54 coefficient54) = 80964264025251610650723884787302400 := by
  decide +kernel

theorem shardValue92_54_2 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_2 0x1) (shortcutOrbit 128 autos54 coefficient54) = 52841867384063882375563240547942400 := by
  decide +kernel

theorem shardValue92_54_3 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_3 0x1) (shortcutOrbit 128 autos54 coefficient54) = 101117863166011642364845604821401600 := by
  decide +kernel

theorem shardValue92_54_4 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_4 0x1) (shortcutOrbit 128 autos54 coefficient54) = 52526963947417290920635870460313600 := by
  decide +kernel

theorem shardValue92_54_5 : orbitGramRoots 25 host92 3
    (taggedRepresentatives tags92_54_5 0x1) (shortcutOrbit 128 autos54 coefficient54) = 2710161998878748306181874989465600 := by
  decide +kernel

end Erdos23Certificate90H8Core
