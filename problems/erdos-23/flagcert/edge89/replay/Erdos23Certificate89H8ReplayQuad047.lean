import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B47 : Matrix 8 := fromRows 8 #[30, 33, 65, 129, 1, 2, 4, 8]

def tags47_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (1, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK47_2 : checkFootprintTags B47 2 tags47_2 = true := by decide +kernel
theorem labelsOK47_2 : checkTagLabels models2 tags47_2 = true := by decide +kernel

def tags47_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (3, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (3, [3, 0, 7]), (1, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (1, [1, 5, 2]), (1, [2, 6, 1]), (0, [1, 2, 7]), (0, [1, 3, 4]), (1, [1, 5, 3]), (0, [1, 3, 6]), (1, [3, 7, 1]), (1, [1, 5, 4]), (0, [1, 4, 6]), (0, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (1, [2, 6, 3]), (1, [3, 7, 2]), (0, [2, 4, 5]), (1, [2, 6, 4]), (0, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (1, [3, 7, 4]), (0, [3, 5, 6]), (1, [3, 7, 5]), (1, [3, 7, 6]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK47_3 : checkFootprintTags B47 3 tags47_3 = true := by decide +kernel
theorem labelsOK47_3 : checkTagLabels models3 tags47_3 = true := by decide +kernel

def tags47_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (13, [0, 1, 5, 2]), (13, [0, 2, 6, 1]), (3, [0, 1, 2, 7]), (11, [0, 1, 3, 4]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (13, [0, 3, 7, 1]), (13, [0, 1, 5, 4]), (3, [0, 1, 4, 6]), (3, [0, 1, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (13, [0, 2, 6, 3]), (13, [0, 3, 7, 2]), (3, [0, 2, 4, 5]), (13, [0, 2, 6, 4]), (3, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (1, [0, 2, 5, 7]), (3, [2, 0, 6, 7]), (3, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (13, [0, 3, 7, 4]), (1, [0, 3, 5, 6]), (3, [3, 0, 7, 5]), (3, [3, 0, 7, 6]), (1, [0, 4, 5, 6]), (1, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (1, [1, 5, 2, 3]), (1, [2, 6, 1, 3]), (1, [3, 7, 1, 2]), (1, [1, 5, 2, 4]), (1, [2, 6, 1, 4]), (0, [1, 2, 4, 7]), (12, [1, 2, 6, 5]), (1, [1, 5, 2, 7]), (1, [2, 6, 1, 7]), (1, [1, 5, 3, 4]), (0, [1, 3, 4, 6]), (1, [3, 7, 1, 4]), (1, [1, 5, 3, 6]), (12, [1, 3, 7, 5]), (1, [3, 7, 1, 6]), (1, [1, 5, 4, 6]), (1, [1, 5, 4, 7]), (0, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (1, [2, 6, 3, 4]), (1, [3, 7, 2, 4]), (1, [2, 6, 3, 5]), (1, [3, 7, 2, 5]), (12, [2, 3, 7, 6]), (1, [2, 6, 4, 5]), (0, [2, 4, 5, 7]), (1, [2, 6, 4, 7]), (1, [2, 6, 5, 7]), (0, [3, 4, 5, 6]), (1, [3, 7, 4, 5]), (1, [3, 7, 4, 6]), (1, [3, 7, 5, 6]), (0, [4, 5, 6, 7])]
theorem tagsOK47_4 : checkFootprintTags B47 4 tags47_4 = true := by decide +kernel
theorem labelsOK47_4 : checkTagLabels models4 tags47_4 = true := by decide +kernel

def tags47_6 : List (RootTag 8) := [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1187, [0, 1, 2, 6, 5, 3]), (1187, [0, 1, 3, 7, 5, 2]), (1187, [0, 2, 3, 7, 6, 1]), (1187, [0, 1, 2, 6, 5, 4]), (77, [0, 1, 5, 2, 4, 7]), (77, [0, 2, 6, 1, 4, 7]), (86, [1, 2, 0, 6, 5, 7]), (77, [0, 1, 5, 3, 4, 6]), (1187, [0, 1, 3, 7, 5, 4]), (77, [0, 3, 7, 1, 4, 6]), (86, [1, 3, 0, 7, 5, 6]), (13, [0, 1, 5, 4, 6, 7]), (77, [0, 2, 6, 3, 4, 5]), (77, [0, 3, 7, 2, 4, 5]), (1187, [0, 2, 3, 7, 6, 4]), (86, [2, 3, 0, 7, 6, 5]), (13, [0, 2, 6, 4, 5, 7]), (13, [0, 3, 7, 4, 5, 6]), (12, [1, 2, 6, 5, 3, 4]), (12, [1, 3, 7, 5, 2, 4]), (12, [2, 3, 7, 6, 1, 4]), (1184, [1, 2, 3, 7, 6, 5]), (12, [1, 2, 6, 5, 4, 7]), (12, [1, 3, 7, 5, 4, 6]), (12, [2, 3, 7, 6, 4, 5])]
theorem tagsOK47_6 : checkFootprintTags B47 6 tags47_6 = true := by decide +kernel
theorem labelsOK47_6 : checkTagLabels models6 tags47_6 = true := by decide +kernel


theorem score47_0 : Erdos23Certificate89H8.block0 B47 = (16819487603784391680000000000000) := by decide +kernel


theorem score47_1 : fastTagged1 B47 tags47_4 + 0 = (-14960323953178380496004517429120) := by decide +kernel


theorem score47_2 : Erdos23Certificate89H8.independentPairScore B47 + (tg3 B47 tags47_6 + 0) = (100786413492166501713298608000) := by decide +kernel


theorem score47_3 : fastTagged4 B47 tags47_4 + 0 = (2058903816531691256701908808320) := by decide +kernel


theorem score47_4 : taggedBlock4 B47 tags47_6 = (0) := by decide +kernel


theorem score47_5 : Erdos23Certificate89H8.block5 B47 = (-556263030867223680000000000000) := by decide +kernel


theorem score47_6 : taggedBlock6 B47 tags47_6 = (4981184100338258293374358080000) := by decide +kernel


theorem score47_7 : taggedBlock7 B47 tags47_6 = (0) := by decide +kernel


theorem score47_8 : fastTagged15 B47 tags47_4 + 0 = (0) := by decide +kernel


theorem score47_9 : taggedBlock9 B47 tags47_6 = (-7073820346944637440000000000000) := by decide +kernel


theorem score47_10 : fastTagged21 B47 tags47_4 + 0 = (17710421551294026254490154425600) := by decide +kernel


theorem score47_11 : taggedBlock11 B47 tags47_6 = (0) := by decide +kernel


theorem score47_12 : taggedBlock12 B47 tags47_6 = (0) := by decide +kernel


theorem score47_13 : fastTagged29 B47 tags47_3 + 0 = (1565940211102964705041102608000) := by decide +kernel


theorem score47_14 : fastTagged30 B47 tags47_4 + 0 = (-2398540803172323925164598644480) := by decide +kernel


theorem score47_15 : fastTagged31 B47 tags47_4 + 0 = (5659615923476259675829372911360) := by decide +kernel


theorem score47_16 : taggedBlock16 B47 tags47_6 = (0) := by decide +kernel


theorem score47_17 : fastTagged37 B47 tags47_3 + 0 = (-3122642557485433546899793920000) := by decide +kernel


theorem score47_18 : taggedBlock18 B47 tags47_6 = (-766600539689920320000000000000) := by decide +kernel


theorem score47_19 : fastTagged43 B47 tags47_4 + 0 = (80607969721933667880443216640) := by decide +kernel


theorem score47_20 : taggedBlock20 B47 tags47_6 = (-39654035129190746880000000000000) := by decide +kernel


theorem score47_21 : fastTagged48 B47 tags47_3 + 0 = (-3598251760566831147378136876800) := by decide +kernel


theorem score47_22 : quadFast49 B47 tags47_2 + 0 = (-6379745655355983794545089120000) := by decide +kernel


theorem score47_23 : taggedBlock23 B47 tags47_6 = (0) := by decide +kernel


theorem score47_24 : fastTagged51 B47 tags47_2 + 0 = (328936738706540560159560057600) := by decide +kernel


theorem score47_25 : Erdos23Certificate89H8.block25 B47 = (26632714082796581760000000000000) := by decide +kernel


theorem score47_26 : taggedBlock26 B47 tags47_6 = (0) := by decide +kernel


theorem score47_27 : Erdos23Certificate89H8.compressedBlock27 B47 = (2447569075037708160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked47 : score (Erdos23Enumeration.matrix 8 0x102084b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B47 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B47 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B47 x y = Erdos23Certificate89H8Core.B47 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B47 symmetric Erdos23Certificate89H8Core.tags47_2  Erdos23Certificate89H8Core.tags47_3  Erdos23Certificate89H8Core.tags47_4  Erdos23Certificate89H8Core.tags47_6
    Erdos23Certificate89H8Core.tagsOK47_2 Erdos23Certificate89H8Core.labelsOK47_2 Erdos23Certificate89H8Core.tagsOK47_3 Erdos23Certificate89H8Core.labelsOK47_3 Erdos23Certificate89H8Core.tagsOK47_4 Erdos23Certificate89H8Core.labelsOK47_4 Erdos23Certificate89H8Core.tagsOK47_6 Erdos23Certificate89H8Core.labelsOK47_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score47_0, Erdos23Certificate89H8Core.score47_1, Erdos23Certificate89H8Core.score47_2, Erdos23Certificate89H8Core.score47_3, Erdos23Certificate89H8Core.score47_4, Erdos23Certificate89H8Core.score47_5, Erdos23Certificate89H8Core.score47_6, Erdos23Certificate89H8Core.score47_7, Erdos23Certificate89H8Core.score47_8, Erdos23Certificate89H8Core.score47_9, Erdos23Certificate89H8Core.score47_10, Erdos23Certificate89H8Core.score47_11, Erdos23Certificate89H8Core.score47_12, Erdos23Certificate89H8Core.score47_13, Erdos23Certificate89H8Core.score47_14, Erdos23Certificate89H8Core.score47_15, Erdos23Certificate89H8Core.score47_16, Erdos23Certificate89H8Core.score47_17, Erdos23Certificate89H8Core.score47_18, Erdos23Certificate89H8Core.score47_19, Erdos23Certificate89H8Core.score47_20, Erdos23Certificate89H8Core.score47_21, Erdos23Certificate89H8Core.score47_22, Erdos23Certificate89H8Core.score47_23, Erdos23Certificate89H8Core.score47_24, Erdos23Certificate89H8Core.score47_25, Erdos23Certificate89H8Core.score47_26, Erdos23Certificate89H8Core.score47_27]
  decide +kernel

end Erdos23Certificate89H8

