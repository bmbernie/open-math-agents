import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B328 : Matrix 8 := fromRows 8 #[198, 57, 57, 6, 6, 6, 1, 1]

def tags328_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK328_2 : checkFootprintTags B328 2 tags328_2 = true := by decide +kernel
theorem labelsOK328_2 : checkTagLabels models2 tags328_2 = true := by decide +kernel

def tags328_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (1, [0, 6, 3]), (1, [0, 7, 3]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [0, 7, 4]), (1, [0, 6, 5]), (1, [0, 7, 5]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK328_3 : checkFootprintTags B328 3 tags328_3 = true := by decide +kernel
theorem labelsOK328_3 : checkTagLabels models3 tags328_3 = true := by decide +kernel

def tags328_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (13, [0, 1, 3, 6]), (13, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 5, 6]), (13, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (13, [0, 2, 3, 6]), (13, [0, 2, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 5, 6]), (13, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (1, [0, 6, 3, 4]), (1, [0, 7, 3, 4]), (1, [0, 6, 3, 5]), (1, [0, 7, 3, 5]), (3, [0, 6, 7, 3]), (1, [0, 6, 4, 5]), (1, [0, 7, 4, 5]), (3, [0, 6, 7, 4]), (3, [0, 6, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (3, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK328_4 : checkFootprintTags B328 4 tags328_4 = true := by decide +kernel
theorem labelsOK328_4 : checkTagLabels models4 tags328_4 = true := by decide +kernel

def tags328_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3302, [1, 2, 0, 6, 3, 4]), (3302, [1, 2, 0, 7, 3, 4]), (3302, [1, 2, 0, 6, 3, 5]), (3302, [1, 2, 0, 7, 3, 5]), (1118, [0, 3, 1, 2, 6, 7]), (3302, [1, 2, 0, 6, 4, 5]), (3302, [1, 2, 0, 7, 4, 5]), (1118, [0, 4, 1, 2, 6, 7]), (1118, [0, 5, 1, 2, 6, 7]), (1101, [1, 0, 6, 3, 4, 5]), (1101, [1, 0, 7, 3, 4, 5]), (1109, [0, 1, 3, 4, 6, 7]), (1109, [0, 1, 3, 5, 6, 7]), (1109, [0, 1, 4, 5, 6, 7]), (1101, [2, 0, 6, 3, 4, 5]), (1101, [2, 0, 7, 3, 4, 5]), (1109, [0, 2, 3, 4, 6, 7]), (1109, [0, 2, 3, 5, 6, 7]), (1109, [0, 2, 4, 5, 6, 7]), (3, [0, 6, 7, 3, 4, 5]), (222, [1, 2, 3, 4, 5, 6]), (222, [1, 2, 3, 4, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (30, [1, 2, 3, 5, 6, 7]), (30, [1, 2, 4, 5, 6, 7]), (11, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 5, 6, 7])]
theorem tagsOK328_6 : checkFootprintTags B328 6 tags328_6 = true := by decide +kernel
theorem labelsOK328_6 : checkTagLabels models6 tags328_6 = true := by decide +kernel


theorem score328_0 : Erdos23Certificate89H8.block0 B328 = (-21796682915108344320000000000000) := by decide +kernel


theorem score328_1 : fastTagged1 B328 tags328_4 + 0 = (0) := by decide +kernel


theorem score328_2 : Erdos23Certificate89H8.independentPairScore B328 + (tg3 B328 tags328_6 + 0) = (0) := by decide +kernel


theorem score328_3 : fastTagged4 B328 tags328_4 + 0 = (-633705330799139992916257848960) := by decide +kernel


theorem score328_4 : taggedBlock4 B328 tags328_6 = (0) := by decide +kernel


theorem score328_5 : Erdos23Certificate89H8.block5 B328 = (-377142069677345280000000000000) := by decide +kernel


theorem score328_6 : taggedBlock6 B328 tags328_6 = (-4768991632449596992859274240000) := by decide +kernel


theorem score328_7 : taggedBlock7 B328 tags328_6 = (0) := by decide +kernel


theorem score328_8 : fastTagged15 B328 tags328_4 + 0 = (27168390611178492542548012531200) := by decide +kernel


theorem score328_9 : taggedBlock9 B328 tags328_6 = (214539328525942506240000000000000) := by decide +kernel


theorem score328_10 : fastTagged21 B328 tags328_4 + 0 = (-35194575441671951283780377748480) := by decide +kernel


theorem score328_11 : taggedBlock11 B328 tags328_6 = (-13371502036386130560000000000000) := by decide +kernel


theorem score328_12 : taggedBlock12 B328 tags328_6 = (-61521564248610238080000000000000) := by decide +kernel


theorem score328_13 : fastTagged29 B328 tags328_3 + 0 = (-2720674383297125664291296198400) := by decide +kernel


theorem score328_14 : fastTagged30 B328 tags328_4 + 0 = (27103605972860176543780668080640) := by decide +kernel


theorem score328_15 : fastTagged31 B328 tags328_4 + 0 = (-27137730976762617723279116321280) := by decide +kernel


theorem score328_16 : taggedBlock16 B328 tags328_6 = (-2873497394494077120000000000000) := by decide +kernel


theorem score328_17 : fastTagged37 B328 tags328_3 + 0 = (-38473211859623478382614390144000) := by decide +kernel


theorem score328_18 : taggedBlock18 B328 tags328_6 = (0) := by decide +kernel


theorem score328_19 : fastTagged43 B328 tags328_4 + 0 = (-5034280264294251581571563285760) := by decide +kernel


theorem score328_20 : taggedBlock20 B328 tags328_6 = (-15977374519068547200000000000000) := by decide +kernel


theorem score328_21 : fastTagged48 B328 tags328_3 + 0 = (-4496024473737174159929350156800) := by decide +kernel


theorem score328_22 : fastTagged49 B328 tags328_2 + 0 = (-3211514999238165065422498368000) := by decide +kernel


theorem score328_23 : taggedBlock23 B328 tags328_6 = (-5467542611088096000000000000000) := by decide +kernel


theorem score328_24 : fastTagged51 B328 tags328_2 + 0 = (-3367947113639387149499390361600) := by decide +kernel


theorem score328_25 : Erdos23Certificate89H8.block25 B328 = (-10599906957803057664000000000000) := by decide +kernel


theorem score328_26 : taggedBlock26 B328 tags328_6 = (0) := by decide +kernel


theorem score328_27 : Erdos23Certificate89H8.compressedBlock27 B328 = (-11895793796378923200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked328 : score (Erdos23Enumeration.matrix 8 0x2099b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B328 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B328 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B328 x y = Erdos23Certificate89H8Core.B328 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B328 symmetric Erdos23Certificate89H8Core.tags328_2  Erdos23Certificate89H8Core.tags328_3  Erdos23Certificate89H8Core.tags328_4  Erdos23Certificate89H8Core.tags328_6
    Erdos23Certificate89H8Core.tagsOK328_2 Erdos23Certificate89H8Core.labelsOK328_2 Erdos23Certificate89H8Core.tagsOK328_3 Erdos23Certificate89H8Core.labelsOK328_3 Erdos23Certificate89H8Core.tagsOK328_4 Erdos23Certificate89H8Core.labelsOK328_4 Erdos23Certificate89H8Core.tagsOK328_6 Erdos23Certificate89H8Core.labelsOK328_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score328_0, Erdos23Certificate89H8Core.score328_1, Erdos23Certificate89H8Core.score328_2, Erdos23Certificate89H8Core.score328_3, Erdos23Certificate89H8Core.score328_4, Erdos23Certificate89H8Core.score328_5, Erdos23Certificate89H8Core.score328_6, Erdos23Certificate89H8Core.score328_7, Erdos23Certificate89H8Core.score328_8, Erdos23Certificate89H8Core.score328_9, Erdos23Certificate89H8Core.score328_10, Erdos23Certificate89H8Core.score328_11, Erdos23Certificate89H8Core.score328_12, Erdos23Certificate89H8Core.score328_13, Erdos23Certificate89H8Core.score328_14, Erdos23Certificate89H8Core.score328_15, Erdos23Certificate89H8Core.score328_16, Erdos23Certificate89H8Core.score328_17, Erdos23Certificate89H8Core.score328_18, Erdos23Certificate89H8Core.score328_19, Erdos23Certificate89H8Core.score328_20, Erdos23Certificate89H8Core.score328_21, Erdos23Certificate89H8Core.score328_22, Erdos23Certificate89H8Core.score328_23, Erdos23Certificate89H8Core.score328_24, Erdos23Certificate89H8Core.score328_25, Erdos23Certificate89H8Core.score328_26, Erdos23Certificate89H8Core.score328_27]
  decide +kernel

end Erdos23Certificate89H8
