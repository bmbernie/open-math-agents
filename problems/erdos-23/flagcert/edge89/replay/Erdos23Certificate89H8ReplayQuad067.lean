import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B67 : Matrix 8 := fromRows 8 #[14, 17, 1, 1, 98, 16, 16, 0]

def tags67_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK67_2 : checkFootprintTags B67 2 tags67_2 = true := by decide +kernel
theorem labelsOK67_2 : checkTagLabels models2 tags67_2 = true := by decide +kernel

def tags67_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (1, [4, 5, 0]), (1, [4, 6, 0]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (1, [4, 5, 2]), (1, [4, 6, 2]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [4, 5, 3]), (1, [4, 6, 3]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK67_3 : checkFootprintTags B67 3 tags67_3 = true := by decide +kernel
theorem labelsOK67_3 : checkTagLabels models3 tags67_3 = true := by decide +kernel

def tags67_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (13, [1, 4, 5, 0]), (13, [1, 4, 6, 0]), (3, [1, 0, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (12, [0, 4, 5, 2]), (12, [0, 4, 6, 2]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (12, [0, 4, 5, 3]), (12, [0, 4, 6, 3]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (3, [4, 5, 6, 0]), (1, [4, 5, 0, 7]), (1, [4, 6, 0, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (3, [4, 1, 5, 2]), (3, [4, 1, 6, 2]), (1, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (3, [4, 1, 5, 3]), (3, [4, 1, 6, 3]), (1, [1, 4, 3, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (11, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (1, [4, 5, 2, 3]), (1, [4, 6, 2, 3]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (3, [4, 5, 6, 2]), (1, [4, 5, 2, 7]), (1, [4, 6, 2, 7]), (0, [2, 5, 6, 7]), (3, [4, 5, 6, 3]), (1, [4, 5, 3, 7]), (1, [4, 6, 3, 7]), (0, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK67_4 : checkFootprintTags B67 4 tags67_4 = true := by decide +kernel
theorem labelsOK67_4 : checkTagLabels models4 tags67_4 = true := by decide +kernel

def tags67_6 : List (RootTag 8) := [(1110, [0, 4, 1, 5, 2, 3]), (1110, [0, 4, 1, 6, 2, 3]), (77, [0, 1, 4, 2, 3, 7]), (11, [0, 1, 2, 3, 5, 6]), (11, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (1110, [4, 0, 1, 2, 5, 6]), (86, [0, 4, 1, 5, 2, 7]), (86, [0, 4, 1, 6, 2, 7]), (3, [0, 1, 2, 5, 6, 7]), (1110, [4, 0, 1, 3, 5, 6]), (86, [0, 4, 1, 5, 3, 7]), (86, [0, 4, 1, 6, 3, 7]), (3, [0, 1, 3, 5, 6, 7]), (77, [4, 1, 0, 5, 6, 7]), (1108, [0, 4, 5, 6, 2, 3]), (76, [0, 4, 5, 2, 3, 7]), (76, [0, 4, 6, 2, 3, 7]), (3, [0, 2, 3, 5, 6, 7]), (76, [4, 0, 2, 5, 6, 7]), (76, [4, 0, 3, 5, 6, 7]), (11, [4, 1, 5, 6, 2, 3]), (3, [4, 1, 5, 2, 3, 7]), (3, [4, 1, 6, 2, 3, 7]), (0, [1, 2, 3, 5, 6, 7]), (11, [4, 1, 5, 6, 2, 7]), (11, [4, 1, 5, 6, 3, 7]), (3, [4, 5, 6, 2, 3, 7])]
theorem tagsOK67_6 : checkFootprintTags B67 6 tags67_6 = true := by decide +kernel
theorem labelsOK67_6 : checkTagLabels models6 tags67_6 = true := by decide +kernel


theorem score67_0 : Erdos23Certificate89H8.block0 B67 = (29691544443415303680000000000000) := by decide +kernel


theorem score67_1 : fastTagged1 B67 tags67_4 + 0 = (15452771707795045911395054284800) := by decide +kernel


theorem score67_2 : Erdos23Certificate89H8.independentPairScore B67 + (tg3 B67 tags67_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score67_3 : fastTagged4 B67 tags67_4 + 0 = (3937539502662326117022726099840) := by decide +kernel


theorem score67_4 : taggedBlock4 B67 tags67_6 = (0) := by decide +kernel


theorem score67_5 : Erdos23Certificate89H8.block5 B67 = (884315587532509440000000000000) := by decide +kernel


theorem score67_6 : taggedBlock6 B67 tags67_6 = (-5353496070096746880000000000000) := by decide +kernel


theorem score67_7 : taggedBlock7 B67 tags67_6 = (0) := by decide +kernel


theorem score67_8 : fastTagged15 B67 tags67_4 + 0 = (0) := by decide +kernel


theorem score67_9 : taggedBlock9 B67 tags67_6 = (-1901753951682816000000000000000) := by decide +kernel


theorem score67_10 : fastTagged21 B67 tags67_4 + 0 = (15180025341101224256677774632960) := by decide +kernel


theorem score67_11 : taggedBlock11 B67 tags67_6 = (11281696228754623332969672672000) := by decide +kernel


theorem score67_12 : taggedBlock12 B67 tags67_6 = (0) := by decide +kernel


theorem score67_13 : fastTagged29 B67 tags67_3 + 0 = (-1659479158225600553388604780800) := by decide +kernel


theorem score67_14 : fastTagged30 B67 tags67_4 + 0 = (140015448229658649633327767040) := by decide +kernel


theorem score67_15 : fastTagged31 B67 tags67_4 + 0 = (-2184494817855459032411132198400) := by decide +kernel


theorem score67_16 : taggedBlock16 B67 tags67_6 = (-11240539776637839360000000000000) := by decide +kernel


theorem score67_17 : fastTagged37 B67 tags67_3 + 0 = (39312539553496427681327007897600) := by decide +kernel


theorem score67_18 : taggedBlock18 B67 tags67_6 = (-20346302046402097920000000000000) := by decide +kernel


theorem score67_19 : fastTagged43 B67 tags67_4 + 0 = (-714057705241388990139832796160) := by decide +kernel


theorem score67_20 : taggedBlock20 B67 tags67_6 = (-10500734010989376000000000000000) := by decide +kernel


theorem score67_21 : fastTagged48 B67 tags67_3 + 0 = (-3225493184102413365263823993600) := by decide +kernel


theorem score67_22 : quadFast49 B67 tags67_2 + 0 = (-1790939485194630299108750016000) := by decide +kernel


theorem score67_23 : taggedBlock23 B67 tags67_6 = (0) := by decide +kernel


theorem score67_24 : fastTagged51 B67 tags67_2 + 0 = (3235546412994746714043181478400) := by decide +kernel


theorem score67_25 : Erdos23Certificate89H8.block25 B67 = (-958851820601756928000000000000) := by decide +kernel


theorem score67_26 : taggedBlock26 B67 tags67_6 = (0) := by decide +kernel


theorem score67_27 : Erdos23Certificate89H8.compressedBlock27 B67 = (-2227497794703054720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked67 : score (Erdos23Enumeration.matrix 8 0x8408b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B67 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B67 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B67 x y = Erdos23Certificate89H8Core.B67 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B67 symmetric Erdos23Certificate89H8Core.tags67_2  Erdos23Certificate89H8Core.tags67_3  Erdos23Certificate89H8Core.tags67_4  Erdos23Certificate89H8Core.tags67_6
    Erdos23Certificate89H8Core.tagsOK67_2 Erdos23Certificate89H8Core.labelsOK67_2 Erdos23Certificate89H8Core.tagsOK67_3 Erdos23Certificate89H8Core.labelsOK67_3 Erdos23Certificate89H8Core.tagsOK67_4 Erdos23Certificate89H8Core.labelsOK67_4 Erdos23Certificate89H8Core.tagsOK67_6 Erdos23Certificate89H8Core.labelsOK67_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score67_0, Erdos23Certificate89H8Core.score67_1, Erdos23Certificate89H8Core.score67_2, Erdos23Certificate89H8Core.score67_3, Erdos23Certificate89H8Core.score67_4, Erdos23Certificate89H8Core.score67_5, Erdos23Certificate89H8Core.score67_6, Erdos23Certificate89H8Core.score67_7, Erdos23Certificate89H8Core.score67_8, Erdos23Certificate89H8Core.score67_9, Erdos23Certificate89H8Core.score67_10, Erdos23Certificate89H8Core.score67_11, Erdos23Certificate89H8Core.score67_12, Erdos23Certificate89H8Core.score67_13, Erdos23Certificate89H8Core.score67_14, Erdos23Certificate89H8Core.score67_15, Erdos23Certificate89H8Core.score67_16, Erdos23Certificate89H8Core.score67_17, Erdos23Certificate89H8Core.score67_18, Erdos23Certificate89H8Core.score67_19, Erdos23Certificate89H8Core.score67_20, Erdos23Certificate89H8Core.score67_21, Erdos23Certificate89H8Core.score67_22, Erdos23Certificate89H8Core.score67_23, Erdos23Certificate89H8Core.score67_24, Erdos23Certificate89H8Core.score67_25, Erdos23Certificate89H8Core.score67_26, Erdos23Certificate89H8Core.score67_27]
  decide +kernel

end Erdos23Certificate89H8

