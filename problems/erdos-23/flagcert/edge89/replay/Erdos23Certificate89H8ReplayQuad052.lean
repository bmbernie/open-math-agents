import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B52 : Matrix 8 := fromRows 8 #[14, 17, 1, 1, 2, 0, 0, 0]

def tags52_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK52_2 : checkFootprintTags B52 2 tags52_2 = true := by decide +kernel
theorem labelsOK52_2 : checkTagLabels models2 tags52_2 = true := by decide +kernel

def tags52_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (0, [1, 3, 5]), (0, [1, 3, 6]), (0, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK52_3 : checkFootprintTags B52 3 tags52_3 = true := by decide +kernel
theorem labelsOK52_3 : checkTagLabels models3 tags52_3 = true := by decide +kernel

def tags52_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (3, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (3, [0, 1, 3, 5]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (3, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (1, [0, 2, 4, 5]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (0, [1, 2, 3, 5]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (1, [1, 4, 2, 5]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (1, [1, 4, 3, 5]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (0, [1, 3, 5, 6]), (0, [1, 3, 5, 7]), (0, [1, 3, 6, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK52_4 : checkFootprintTags B52 4 tags52_4 = true := by decide +kernel
theorem labelsOK52_4 : checkTagLabels models4 tags52_4 = true := by decide +kernel

def tags52_6 : List (RootTag 8) := [(77, [0, 1, 4, 2, 3, 5]), (77, [0, 1, 4, 2, 3, 6]), (77, [0, 1, 4, 2, 3, 7]), (11, [0, 1, 2, 3, 5, 6]), (11, [0, 1, 2, 3, 5, 7]), (11, [0, 1, 2, 3, 6, 7]), (13, [0, 1, 4, 2, 5, 6]), (13, [0, 1, 4, 2, 5, 7]), (13, [0, 1, 4, 2, 6, 7]), (3, [0, 1, 2, 5, 6, 7]), (13, [0, 1, 4, 3, 5, 6]), (13, [0, 1, 4, 3, 5, 7]), (13, [0, 1, 4, 3, 6, 7]), (3, [0, 1, 3, 5, 6, 7]), (3, [1, 0, 4, 5, 6, 7]), (3, [0, 2, 3, 4, 5, 6]), (3, [0, 2, 3, 4, 5, 7]), (3, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (1, [0, 2, 4, 5, 6, 7]), (1, [0, 3, 4, 5, 6, 7]), (1, [1, 4, 2, 3, 5, 6]), (1, [1, 4, 2, 3, 5, 7]), (1, [1, 4, 2, 3, 6, 7]), (0, [1, 2, 3, 5, 6, 7]), (1, [1, 4, 2, 5, 6, 7]), (1, [1, 4, 3, 5, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK52_6 : checkFootprintTags B52 6 tags52_6 = true := by decide +kernel
theorem labelsOK52_6 : checkTagLabels models6 tags52_6 = true := by decide +kernel


theorem score52_0 : Erdos23Certificate89H8.block0 B52 = (55435658122677127680000000000000) := by decide +kernel


theorem score52_1 : fastTagged1 B52 tags52_4 + 0 = (0) := by decide +kernel


theorem score52_2 : Erdos23Certificate89H8.independentPairScore B52 + (tg3 B52 tags52_6 + 0) = (-72516343414269807360000000000000) := by decide +kernel


theorem score52_3 : fastTagged4 B52 tags52_4 + 0 = (-9850056332138769878155185194880) := by decide +kernel


theorem score52_4 : taggedBlock4 B52 tags52_6 = (0) := by decide +kernel


theorem score52_5 : Erdos23Certificate89H8.block5 B52 = (-556263030867223680000000000000) := by decide +kernel


theorem score52_6 : taggedBlock6 B52 tags52_6 = (-5404121464643858880000000000000) := by decide +kernel


theorem score52_7 : taggedBlock7 B52 tags52_6 = (0) := by decide +kernel


theorem score52_8 : fastTagged15 B52 tags52_4 + 0 = (0) := by decide +kernel


theorem score52_9 : taggedBlock9 B52 tags52_6 = (-13128441446450373120000000000000) := by decide +kernel


theorem score52_10 : fastTagged21 B52 tags52_4 + 0 = (10201031097391710898467425280000) := by decide +kernel


theorem score52_11 : taggedBlock11 B52 tags52_6 = (-148632049662647443200000000000000) := by decide +kernel


theorem score52_12 : taggedBlock12 B52 tags52_6 = (0) := by decide +kernel


theorem score52_13 : fastTagged29 B52 tags52_3 + 0 = (1917239736192572264744080656000) := by decide +kernel


theorem score52_14 : fastTagged30 B52 tags52_4 + 0 = (102801666339744415202495843781120) := by decide +kernel


theorem score52_15 : fastTagged31 B52 tags52_4 + 0 = (4774183556008217455377042739200) := by decide +kernel


theorem score52_16 : taggedBlock16 B52 tags52_6 = (0) := by decide +kernel


theorem score52_17 : fastTagged37 B52 tags52_3 + 0 = (25026728462470132260769913529600) := by decide +kernel


theorem score52_18 : taggedBlock18 B52 tags52_6 = (0) := by decide +kernel


theorem score52_19 : fastTagged43 B52 tags52_4 + 0 = (71615412823876964938239982767360) := by decide +kernel


theorem score52_20 : taggedBlock20 B52 tags52_6 = (-20632445580798817920000000000000) := by decide +kernel


theorem score52_21 : fastTagged48 B52 tags52_3 + 0 = (-42075573918374746356908716800) := by decide +kernel


theorem score52_22 : quadFast49 B52 tags52_2 + 0 = (-577370629425812931334600128000) := by decide +kernel


theorem score52_23 : taggedBlock23 B52 tags52_6 = (0) := by decide +kernel


theorem score52_24 : fastTagged51 B52 tags52_2 + 0 = (1791306886441634384481751276800) := by decide +kernel


theorem score52_25 : Erdos23Certificate89H8.block25 B52 = (-19349994281714933760000000000000) := by decide +kernel


theorem score52_26 : taggedBlock26 B52 tags52_6 = (0) := by decide +kernel


theorem score52_27 : Erdos23Certificate89H8.compressedBlock27 B52 = (16989285666229652160000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked52 : score (Erdos23Enumeration.matrix 8 0x8b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B52 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B52 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B52 x y = Erdos23Certificate89H8Core.B52 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B52 symmetric Erdos23Certificate89H8Core.tags52_2  Erdos23Certificate89H8Core.tags52_3  Erdos23Certificate89H8Core.tags52_4  Erdos23Certificate89H8Core.tags52_6
    Erdos23Certificate89H8Core.tagsOK52_2 Erdos23Certificate89H8Core.labelsOK52_2 Erdos23Certificate89H8Core.tagsOK52_3 Erdos23Certificate89H8Core.labelsOK52_3 Erdos23Certificate89H8Core.tagsOK52_4 Erdos23Certificate89H8Core.labelsOK52_4 Erdos23Certificate89H8Core.tagsOK52_6 Erdos23Certificate89H8Core.labelsOK52_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score52_0, Erdos23Certificate89H8Core.score52_1, Erdos23Certificate89H8Core.score52_2, Erdos23Certificate89H8Core.score52_3, Erdos23Certificate89H8Core.score52_4, Erdos23Certificate89H8Core.score52_5, Erdos23Certificate89H8Core.score52_6, Erdos23Certificate89H8Core.score52_7, Erdos23Certificate89H8Core.score52_8, Erdos23Certificate89H8Core.score52_9, Erdos23Certificate89H8Core.score52_10, Erdos23Certificate89H8Core.score52_11, Erdos23Certificate89H8Core.score52_12, Erdos23Certificate89H8Core.score52_13, Erdos23Certificate89H8Core.score52_14, Erdos23Certificate89H8Core.score52_15, Erdos23Certificate89H8Core.score52_16, Erdos23Certificate89H8Core.score52_17, Erdos23Certificate89H8Core.score52_18, Erdos23Certificate89H8Core.score52_19, Erdos23Certificate89H8Core.score52_20, Erdos23Certificate89H8Core.score52_21, Erdos23Certificate89H8Core.score52_22, Erdos23Certificate89H8Core.score52_23, Erdos23Certificate89H8Core.score52_24, Erdos23Certificate89H8Core.score52_25, Erdos23Certificate89H8Core.score52_26, Erdos23Certificate89H8Core.score52_27]
  decide +kernel

end Erdos23Certificate89H8

