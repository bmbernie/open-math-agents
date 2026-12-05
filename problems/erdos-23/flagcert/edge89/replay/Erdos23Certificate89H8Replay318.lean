import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B318 : Matrix 8 := fromRows 8 #[6, 121, 153, 6, 6, 2, 2, 4]

def tags318_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK318_2 : checkFootprintTags B318 2 tags318_2 = true := by decide +kernel
theorem labelsOK318_2 : checkTagLabels models2 tags318_2 = true := by decide +kernel

def tags318_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (0, [2, 5, 6]), (1, [2, 7, 5]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK318_3 : checkFootprintTags B318 3 tags318_3 = true := by decide +kernel
theorem labelsOK318_3 : checkTagLabels models3 tags318_3 = true := by decide +kernel

def tags318_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (11, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (3, [2, 0, 7, 5]), (3, [2, 0, 7, 6]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [1, 3, 2, 6]), (13, [2, 3, 1, 7]), (13, [1, 4, 2, 5]), (13, [1, 4, 2, 6]), (13, [2, 4, 1, 7]), (3, [1, 5, 6, 2]), (12, [1, 2, 7, 5]), (12, [1, 2, 7, 6]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (11, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (3, [2, 3, 7, 5]), (3, [2, 3, 7, 6]), (1, [2, 4, 5, 6]), (3, [2, 4, 7, 5]), (3, [2, 4, 7, 6]), (1, [2, 7, 5, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK318_4 : checkFootprintTags B318 4 tags318_4 = true := by decide +kernel
theorem labelsOK318_4 : checkTagLabels models4 tags318_4 = true := by decide +kernel

def tags318_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (1246, [2, 1, 0, 3, 4, 7]), (1118, [1, 2, 0, 3, 5, 6]), (1182, [1, 2, 0, 3, 7, 5]), (1182, [1, 2, 0, 3, 7, 6]), (1118, [1, 2, 0, 4, 5, 6]), (1182, [1, 2, 0, 4, 7, 5]), (1182, [1, 2, 0, 4, 7, 6]), (1110, [1, 2, 0, 7, 5, 6]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (75, [1, 0, 3, 4, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 4, 5, 6, 7]), (11, [2, 0, 3, 4, 5, 6]), (75, [2, 0, 3, 4, 7, 5]), (75, [2, 0, 3, 4, 7, 6]), (11, [2, 0, 3, 7, 5, 6]), (11, [2, 0, 4, 7, 5, 6]), (0, [0, 3, 4, 5, 6, 7]), (1118, [1, 2, 3, 4, 5, 6]), (1182, [1, 2, 3, 4, 7, 5]), (1182, [1, 2, 3, 4, 7, 6]), (1110, [1, 2, 3, 7, 5, 6]), (1110, [1, 2, 4, 7, 5, 6]), (75, [1, 3, 4, 5, 6, 7]), (11, [2, 3, 4, 7, 5, 6])]
theorem tagsOK318_6 : checkFootprintTags B318 6 tags318_6 = true := by decide +kernel
theorem labelsOK318_6 : checkTagLabels models6 tags318_6 = true := by decide +kernel


theorem score318_0 : Erdos23Certificate89H8.block0 B318 = (-8924626075477432320000000000000) := by decide +kernel


theorem score318_1 : fastTagged1 B318 tags318_4 + 0 = (-13799514240303323441955312960000) := by decide +kernel


theorem score318_2 : Erdos23Certificate89H8.independentPairScore B318 + (tg3 B318 tags318_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score318_3 : fastTagged4 B318 tags318_4 + 0 = (-2391393030226745745507457550400) := by decide +kernel


theorem score318_4 : taggedBlock4 B318 tags318_6 = (0) := by decide +kernel


theorem score318_5 : Erdos23Certificate89H8.block5 B318 = (6703917464120405760000000000000) := by decide +kernel


theorem score318_6 : taggedBlock6 B318 tags318_6 = (0) := by decide +kernel


theorem score318_7 : taggedBlock7 B318 tags318_6 = (0) := by decide +kernel


theorem score318_8 : fastTagged15 B318 tags318_4 + 0 = (32553201727599976739156725463040) := by decide +kernel


theorem score318_9 : taggedBlock9 B318 tags318_6 = (0) := by decide +kernel


theorem score318_10 : fastTagged21 B318 tags318_4 + 0 = (7740883636470192691712261894400) := by decide +kernel


theorem score318_11 : taggedBlock11 B318 tags318_6 = (10655368911782844480000000000000) := by decide +kernel


theorem score318_12 : taggedBlock12 B318 tags318_6 = (0) := by decide +kernel


theorem score318_13 : fastTagged29 B318 tags318_3 + 0 = (-1300509774927132662966737910400) := by decide +kernel


theorem score318_14 : fastTagged30 B318 tags318_4 + 0 = (-16709837760394983368326353945600) := by decide +kernel


theorem score318_15 : fastTagged31 B318 tags318_4 + 0 = (222707215270167038130442060800) := by decide +kernel


theorem score318_16 : taggedBlock16 B318 tags318_6 = (-3351929384005392960000000000000) := by decide +kernel


theorem score318_17 : fastTagged37 B318 tags318_3 + 0 = (24907290778728533519238226147200) := by decide +kernel


theorem score318_18 : taggedBlock18 B318 tags318_6 = (27458685737366970240000000000000) := by decide +kernel


theorem score318_19 : fastTagged43 B318 tags318_4 + 0 = (-7984516445866762272690148258560) := by decide +kernel


theorem score318_20 : taggedBlock20 B318 tags318_6 = (0) := by decide +kernel


theorem score318_21 : fastTagged48 B318 tags318_3 + 0 = (2595446489426255642192286902400) := by decide +kernel


theorem score318_22 : fastTagged49 B318 tags318_2 + 0 = (20933368546237718645795789376000) := by decide +kernel


theorem score318_23 : taggedBlock23 B318 tags318_6 = (-3389876418874619520000000000000) := by decide +kernel


theorem score318_24 : fastTagged51 B318 tags318_2 + 0 = (-1833499411393350973104742694400) := by decide +kernel


theorem score318_25 : Erdos23Certificate89H8.block25 B318 = (18854552159635788288000000000000) := by decide +kernel


theorem score318_26 : taggedBlock26 B318 tags318_6 = (-7274296909351200960000000000000) := by decide +kernel


theorem score318_27 : Erdos23Certificate89H8.compressedBlock27 B318 = (-28671523450441724160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked318 : score (Erdos23Enumeration.matrix 8 0x8109b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B318 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B318 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B318 x y = Erdos23Certificate89H8Core.B318 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B318 symmetric Erdos23Certificate89H8Core.tags318_2  Erdos23Certificate89H8Core.tags318_3  Erdos23Certificate89H8Core.tags318_4  Erdos23Certificate89H8Core.tags318_6
    Erdos23Certificate89H8Core.tagsOK318_2 Erdos23Certificate89H8Core.labelsOK318_2 Erdos23Certificate89H8Core.tagsOK318_3 Erdos23Certificate89H8Core.labelsOK318_3 Erdos23Certificate89H8Core.tagsOK318_4 Erdos23Certificate89H8Core.labelsOK318_4 Erdos23Certificate89H8Core.tagsOK318_6 Erdos23Certificate89H8Core.labelsOK318_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score318_0, Erdos23Certificate89H8Core.score318_1, Erdos23Certificate89H8Core.score318_2, Erdos23Certificate89H8Core.score318_3, Erdos23Certificate89H8Core.score318_4, Erdos23Certificate89H8Core.score318_5, Erdos23Certificate89H8Core.score318_6, Erdos23Certificate89H8Core.score318_7, Erdos23Certificate89H8Core.score318_8, Erdos23Certificate89H8Core.score318_9, Erdos23Certificate89H8Core.score318_10, Erdos23Certificate89H8Core.score318_11, Erdos23Certificate89H8Core.score318_12, Erdos23Certificate89H8Core.score318_13, Erdos23Certificate89H8Core.score318_14, Erdos23Certificate89H8Core.score318_15, Erdos23Certificate89H8Core.score318_16, Erdos23Certificate89H8Core.score318_17, Erdos23Certificate89H8Core.score318_18, Erdos23Certificate89H8Core.score318_19, Erdos23Certificate89H8Core.score318_20, Erdos23Certificate89H8Core.score318_21, Erdos23Certificate89H8Core.score318_22, Erdos23Certificate89H8Core.score318_23, Erdos23Certificate89H8Core.score318_24, Erdos23Certificate89H8Core.score318_25, Erdos23Certificate89H8Core.score318_26, Erdos23Certificate89H8Core.score318_27]
  decide +kernel

end Erdos23Certificate89H8
