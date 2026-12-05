import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B39 : Matrix 8 := fromRows 8 #[62, 65, 129, 1, 1, 1, 2, 4]

def tags39_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (1, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK39_2 : checkFootprintTags B39 2 tags39_2 = true := by decide +kernel
theorem labelsOK39_2 : checkTagLabels models2 tags39_2 = true := by decide +kernel

def tags39_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [0, 1, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (3, [0, 2, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (3, [0, 3, 4]), (3, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (3, [0, 4, 5]), (1, [0, 4, 6]), (1, [0, 4, 7]), (1, [0, 5, 6]), (1, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (0, [1, 2, 4]), (0, [1, 2, 5]), (1, [1, 6, 2]), (1, [2, 7, 1]), (0, [1, 3, 4]), (0, [1, 3, 5]), (1, [1, 6, 3]), (0, [1, 3, 7]), (0, [1, 4, 5]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (1, [2, 7, 3]), (0, [2, 4, 5]), (0, [2, 4, 6]), (1, [2, 7, 4]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK39_3 : checkFootprintTags B39 3 tags39_3 = true := by decide +kernel
theorem labelsOK39_3 : checkTagLabels models3 tags39_3 = true := by decide +kernel

def tags39_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (11, [0, 1, 2, 4]), (11, [0, 1, 2, 5]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (11, [0, 1, 3, 4]), (11, [0, 1, 3, 5]), (13, [0, 1, 6, 3]), (3, [0, 1, 3, 7]), (11, [0, 1, 4, 5]), (13, [0, 1, 6, 4]), (3, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (3, [0, 1, 5, 7]), (3, [1, 0, 6, 7]), (11, [0, 2, 3, 4]), (11, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (13, [0, 2, 7, 3]), (11, [0, 2, 4, 5]), (3, [0, 2, 4, 6]), (13, [0, 2, 7, 4]), (3, [0, 2, 5, 6]), (13, [0, 2, 7, 5]), (3, [2, 0, 7, 6]), (11, [0, 3, 4, 5]), (3, [0, 3, 4, 6]), (3, [0, 3, 4, 7]), (3, [0, 3, 5, 6]), (3, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (3, [0, 4, 5, 6]), (3, [0, 4, 5, 7]), (1, [0, 4, 6, 7]), (1, [0, 5, 6, 7]), (0, [1, 2, 3, 4]), (0, [1, 2, 3, 5]), (1, [1, 6, 2, 3]), (1, [2, 7, 1, 3]), (0, [1, 2, 4, 5]), (1, [1, 6, 2, 4]), (1, [2, 7, 1, 4]), (1, [1, 6, 2, 5]), (1, [2, 7, 1, 5]), (12, [1, 2, 7, 6]), (0, [1, 3, 4, 5]), (1, [1, 6, 3, 4]), (0, [1, 3, 4, 7]), (1, [1, 6, 3, 5]), (0, [1, 3, 5, 7]), (1, [1, 6, 3, 7]), (1, [1, 6, 4, 5]), (0, [1, 4, 5, 7]), (1, [1, 6, 4, 7]), (1, [1, 6, 5, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (1, [2, 7, 3, 4]), (0, [2, 3, 5, 6]), (1, [2, 7, 3, 5]), (1, [2, 7, 3, 6]), (0, [2, 4, 5, 6]), (1, [2, 7, 4, 5]), (1, [2, 7, 4, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK39_4 : checkFootprintTags B39 4 tags39_4 = true := by decide +kernel
theorem labelsOK39_4 : checkTagLabels models4 tags39_4 = true := by decide +kernel

def tags39_6 : List (RootTag 8) := [(1099, [0, 1, 2, 3, 4, 5]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 1, 6, 2, 3, 5]), (1101, [0, 2, 7, 1, 3, 5]), (1187, [0, 1, 2, 7, 6, 3]), (1101, [0, 1, 6, 2, 4, 5]), (1101, [0, 2, 7, 1, 4, 5]), (1187, [0, 1, 2, 7, 6, 4]), (1187, [0, 1, 2, 7, 6, 5]), (1101, [0, 1, 6, 3, 4, 5]), (75, [0, 1, 3, 4, 5, 7]), (77, [0, 1, 6, 3, 4, 7]), (77, [0, 1, 6, 3, 5, 7]), (77, [0, 1, 6, 4, 5, 7]), (75, [0, 2, 3, 4, 5, 6]), (1101, [0, 2, 7, 3, 4, 5]), (77, [0, 2, 7, 3, 4, 6]), (77, [0, 2, 7, 3, 5, 6]), (77, [0, 2, 7, 4, 5, 6]), (11, [0, 3, 4, 5, 6, 7]), (1, [1, 6, 2, 3, 4, 5]), (1, [2, 7, 1, 3, 4, 5]), (12, [1, 2, 7, 6, 3, 4]), (12, [1, 2, 7, 6, 3, 5]), (12, [1, 2, 7, 6, 4, 5]), (1, [1, 6, 3, 4, 5, 7]), (1, [2, 7, 3, 4, 5, 6])]
theorem tagsOK39_6 : checkFootprintTags B39 6 tags39_6 = true := by decide +kernel
theorem labelsOK39_6 : checkTagLabels models6 tags39_6 = true := by decide +kernel


theorem score39_0 : Erdos23Certificate89H8.block0 B39 = (16819487603784391680000000000000) := by decide +kernel


theorem score39_1 : fastTagged1 B39 tags39_4 + 0 = (-1391291623828467587085534259200) := by decide +kernel


theorem score39_2 : Erdos23Certificate89H8.independentPairScore B39 + (tg3 B39 tags39_6 + 0) = (0) := by decide +kernel


theorem score39_3 : fastTagged4 B39 tags39_4 + 0 = (-10924488257818053173973228846720) := by decide +kernel


theorem score39_4 : taggedBlock4 B39 tags39_6 = (0) := by decide +kernel


theorem score39_5 : Erdos23Certificate89H8.block5 B39 = (-1483368082312596480000000000000) := by decide +kernel


theorem score39_6 : taggedBlock6 B39 tags39_6 = (7888073576720191298616930912000) := by decide +kernel


theorem score39_7 : taggedBlock7 B39 tags39_6 = (0) := by decide +kernel


theorem score39_8 : fastTagged15 B39 tags39_4 + 0 = (0) := by decide +kernel


theorem score39_9 : taggedBlock9 B39 tags39_6 = (0) := by decide +kernel


theorem score39_10 : fastTagged21 B39 tags39_4 + 0 = (14256714895118658928148684497920) := by decide +kernel


theorem score39_11 : taggedBlock11 B39 tags39_6 = (-14891085618334168320000000000000) := by decide +kernel


theorem score39_12 : taggedBlock12 B39 tags39_6 = (0) := by decide +kernel


theorem score39_13 : fastTagged29 B39 tags39_3 + 0 = (6011574868255970535576963955200) := by decide +kernel


theorem score39_14 : fastTagged30 B39 tags39_4 + 0 = (24089106415124888975176660823040) := by decide +kernel


theorem score39_15 : fastTagged31 B39 tags39_4 + 0 = (7736192607498123888501488789760) := by decide +kernel


theorem score39_16 : taggedBlock16 B39 tags39_6 = (0) := by decide +kernel


theorem score39_17 : fastTagged37 B39 tags39_3 + 0 = (-8653795905087692955025218835200) := by decide +kernel


theorem score39_18 : taggedBlock18 B39 tags39_6 = (-5036713166478470400000000000000) := by decide +kernel


theorem score39_19 : fastTagged43 B39 tags39_4 + 0 = (-27928604391817107836434976340480) := by decide +kernel


theorem score39_20 : taggedBlock20 B39 tags39_6 = (-41404529206383235200000000000000) := by decide +kernel


theorem score39_21 : fastTagged48 B39 tags39_3 + 0 = (2766126833125149858971546016000) := by decide +kernel


theorem score39_22 : quadFast49 B39 tags39_2 + 0 = (-4380597848007671734466557920000) := by decide +kernel


theorem score39_23 : taggedBlock23 B39 tags39_6 = (0) := by decide +kernel


theorem score39_24 : fastTagged51 B39 tags39_2 + 0 = (-3634616976687140850787736678400) := by decide +kernel


theorem score39_25 : Erdos23Certificate89H8.block25 B39 = (39266394282039399552000000000000) := by decide +kernel


theorem score39_26 : taggedBlock26 B39 tags39_6 = (4093760165435740800000000000000) := by decide +kernel


theorem score39_27 : Erdos23Certificate89H8.compressedBlock27 B39 = (-3320976968865864000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked39 : score (Erdos23Enumeration.matrix 8 0x81044b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B39 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B39 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B39 x y = Erdos23Certificate89H8Core.B39 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B39 symmetric Erdos23Certificate89H8Core.tags39_2  Erdos23Certificate89H8Core.tags39_3  Erdos23Certificate89H8Core.tags39_4  Erdos23Certificate89H8Core.tags39_6
    Erdos23Certificate89H8Core.tagsOK39_2 Erdos23Certificate89H8Core.labelsOK39_2 Erdos23Certificate89H8Core.tagsOK39_3 Erdos23Certificate89H8Core.labelsOK39_3 Erdos23Certificate89H8Core.tagsOK39_4 Erdos23Certificate89H8Core.labelsOK39_4 Erdos23Certificate89H8Core.tagsOK39_6 Erdos23Certificate89H8Core.labelsOK39_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score39_0, Erdos23Certificate89H8Core.score39_1, Erdos23Certificate89H8Core.score39_2, Erdos23Certificate89H8Core.score39_3, Erdos23Certificate89H8Core.score39_4, Erdos23Certificate89H8Core.score39_5, Erdos23Certificate89H8Core.score39_6, Erdos23Certificate89H8Core.score39_7, Erdos23Certificate89H8Core.score39_8, Erdos23Certificate89H8Core.score39_9, Erdos23Certificate89H8Core.score39_10, Erdos23Certificate89H8Core.score39_11, Erdos23Certificate89H8Core.score39_12, Erdos23Certificate89H8Core.score39_13, Erdos23Certificate89H8Core.score39_14, Erdos23Certificate89H8Core.score39_15, Erdos23Certificate89H8Core.score39_16, Erdos23Certificate89H8Core.score39_17, Erdos23Certificate89H8Core.score39_18, Erdos23Certificate89H8Core.score39_19, Erdos23Certificate89H8Core.score39_20, Erdos23Certificate89H8Core.score39_21, Erdos23Certificate89H8Core.score39_22, Erdos23Certificate89H8Core.score39_23, Erdos23Certificate89H8Core.score39_24, Erdos23Certificate89H8Core.score39_25, Erdos23Certificate89H8Core.score39_26, Erdos23Certificate89H8Core.score39_27]
  decide +kernel

end Erdos23Certificate89H8

