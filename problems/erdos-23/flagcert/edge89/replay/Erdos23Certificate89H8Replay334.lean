import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B334 : Matrix 8 := fromRows 8 #[6, 121, 185, 6, 6, 6, 2, 4]

def tags334_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (1, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK334_2 : checkFootprintTags B334 2 tags334_2 = true := by decide +kernel
theorem labelsOK334_2 : checkTagLabels models2 tags334_2 = true := by decide +kernel

def tags334_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (1, [0, 2, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (1, [1, 6, 2]), (1, [2, 7, 1]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [2, 3, 5]), (1, [2, 3, 6]), (3, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 5, 6]), (3, [2, 5, 7]), (1, [2, 7, 6]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK334_3 : checkFootprintTags B334 3 tags334_3 = true := by decide +kernel
theorem labelsOK334_3 : checkTagLabels models3 tags334_3 = true := by decide +kernel

def tags334_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (13, [0, 1, 6, 2]), (13, [0, 2, 7, 1]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (11, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 5, 6]), (11, [2, 0, 5, 7]), (3, [2, 0, 7, 6]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (13, [1, 3, 2, 6]), (13, [2, 3, 1, 7]), (30, [1, 2, 4, 5]), (13, [1, 4, 2, 6]), (13, [2, 4, 1, 7]), (13, [1, 5, 2, 6]), (13, [2, 5, 1, 7]), (12, [1, 2, 7, 6]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (11, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (11, [2, 3, 4, 7]), (3, [2, 3, 5, 6]), (11, [2, 3, 5, 7]), (3, [2, 3, 7, 6]), (3, [2, 4, 5, 6]), (11, [2, 4, 5, 7]), (3, [2, 4, 7, 6]), (3, [2, 5, 7, 6]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK334_4 : checkFootprintTags B334 4 tags334_4 = true := by decide +kernel
theorem labelsOK334_4 : checkTagLabels models4 tags334_4 = true := by decide +kernel

def tags334_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (1246, [2, 1, 0, 3, 4, 7]), (1246, [1, 2, 0, 3, 5, 6]), (1246, [2, 1, 0, 3, 5, 7]), (1182, [1, 2, 0, 3, 7, 6]), (1246, [1, 2, 0, 4, 5, 6]), (1246, [2, 1, 0, 4, 5, 7]), (1182, [1, 2, 0, 4, 7, 6]), (1182, [1, 2, 0, 5, 7, 6]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (75, [1, 0, 3, 4, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 4, 5, 6, 7]), (75, [2, 0, 3, 4, 5, 6]), (1099, [2, 0, 3, 4, 5, 7]), (75, [2, 0, 3, 4, 7, 6]), (75, [2, 0, 3, 5, 7, 6]), (75, [2, 0, 4, 5, 7, 6]), (0, [0, 3, 4, 5, 6, 7]), (1246, [1, 2, 3, 4, 5, 6]), (1246, [2, 1, 3, 4, 5, 7]), (1182, [1, 2, 3, 4, 7, 6]), (1182, [1, 2, 3, 5, 7, 6]), (1182, [1, 2, 4, 5, 7, 6]), (75, [1, 3, 4, 5, 6, 7]), (75, [2, 3, 4, 5, 7, 6])]
theorem tagsOK334_6 : checkFootprintTags B334 6 tags334_6 = true := by decide +kernel
theorem labelsOK334_6 : checkTagLabels models6 tags334_6 = true := by decide +kernel


theorem score334_0 : Erdos23Certificate89H8.block0 B334 = (-21796682915108344320000000000000) := by decide +kernel


theorem score334_1 : fastTagged1 B334 tags334_4 + 0 = (27873187277465598741694326412800) := by decide +kernel


theorem score334_2 : Erdos23Certificate89H8.independentPairScore B334 + (tg3 B334 tags334_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score334_3 : fastTagged4 B334 tags334_4 + 0 = (19630403690233039665121240819200) := by decide +kernel


theorem score334_4 : taggedBlock4 B334 tags334_6 = (0) := by decide +kernel


theorem score334_5 : Erdos23Certificate89H8.block5 B334 = (6980376140429852160000000000000) := by decide +kernel


theorem score334_6 : taggedBlock6 B334 tags334_6 = (0) := by decide +kernel


theorem score334_7 : taggedBlock7 B334 tags334_6 = (0) := by decide +kernel


theorem score334_8 : fastTagged15 B334 tags334_4 + 0 = (4006351638529009525136382059520) := by decide +kernel


theorem score334_9 : taggedBlock9 B334 tags334_6 = (0) := by decide +kernel


theorem score334_10 : fastTagged21 B334 tags334_4 + 0 = (-2256233470772245109934243840000) := by decide +kernel


theorem score334_11 : taggedBlock11 B334 tags334_6 = (-6709669682863150080000000000000) := by decide +kernel


theorem score334_12 : taggedBlock12 B334 tags334_6 = (0) := by decide +kernel


theorem score334_13 : fastTagged29 B334 tags334_3 + 0 = (-11566501173548972152995144960000) := by decide +kernel


theorem score334_14 : fastTagged30 B334 tags334_4 + 0 = (0) := by decide +kernel


theorem score334_15 : fastTagged31 B334 tags334_4 + 0 = (14948193012808432488378011458560) := by decide +kernel


theorem score334_16 : taggedBlock16 B334 tags334_6 = (-4079614403017359360000000000000) := by decide +kernel


theorem score334_17 : fastTagged37 B334 tags334_3 + 0 = (38239082105340322650549853440000) := by decide +kernel


theorem score334_18 : taggedBlock18 B334 tags334_6 = (-10992607409603635200000000000000) := by decide +kernel


theorem score334_19 : fastTagged43 B334 tags334_4 + 0 = (10372130849720486430812241699840) := by decide +kernel


theorem score334_20 : taggedBlock20 B334 tags334_6 = (-5845428164820625920000000000000) := by decide +kernel


theorem score334_21 : fastTagged48 B334 tags334_3 + 0 = (290119236130681544045200896000) := by decide +kernel


theorem score334_22 : fastTagged49 B334 tags334_2 + 0 = (30559898159726777648294463360000) := by decide +kernel


theorem score334_23 : taggedBlock23 B334 tags334_6 = (0) := by decide +kernel


theorem score334_24 : fastTagged51 B334 tags334_2 + 0 = (-760575684355553840539293158400) := by decide +kernel


theorem score334_25 : Erdos23Certificate89H8.block25 B334 = (18166352013565088256000000000000) := by decide +kernel


theorem score334_26 : taggedBlock26 B334 tags334_6 = (-15745231405522080000000000000000) := by decide +kernel


theorem score334_27 : Erdos23Certificate89H8.compressedBlock27 B334 = (-34297095553996302720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked334 : score (Erdos23Enumeration.matrix 8 0x8119b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B334 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B334 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B334 x y = Erdos23Certificate89H8Core.B334 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B334 symmetric Erdos23Certificate89H8Core.tags334_2  Erdos23Certificate89H8Core.tags334_3  Erdos23Certificate89H8Core.tags334_4  Erdos23Certificate89H8Core.tags334_6
    Erdos23Certificate89H8Core.tagsOK334_2 Erdos23Certificate89H8Core.labelsOK334_2 Erdos23Certificate89H8Core.tagsOK334_3 Erdos23Certificate89H8Core.labelsOK334_3 Erdos23Certificate89H8Core.tagsOK334_4 Erdos23Certificate89H8Core.labelsOK334_4 Erdos23Certificate89H8Core.tagsOK334_6 Erdos23Certificate89H8Core.labelsOK334_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score334_0, Erdos23Certificate89H8Core.score334_1, Erdos23Certificate89H8Core.score334_2, Erdos23Certificate89H8Core.score334_3, Erdos23Certificate89H8Core.score334_4, Erdos23Certificate89H8Core.score334_5, Erdos23Certificate89H8Core.score334_6, Erdos23Certificate89H8Core.score334_7, Erdos23Certificate89H8Core.score334_8, Erdos23Certificate89H8Core.score334_9, Erdos23Certificate89H8Core.score334_10, Erdos23Certificate89H8Core.score334_11, Erdos23Certificate89H8Core.score334_12, Erdos23Certificate89H8Core.score334_13, Erdos23Certificate89H8Core.score334_14, Erdos23Certificate89H8Core.score334_15, Erdos23Certificate89H8Core.score334_16, Erdos23Certificate89H8Core.score334_17, Erdos23Certificate89H8Core.score334_18, Erdos23Certificate89H8Core.score334_19, Erdos23Certificate89H8Core.score334_20, Erdos23Certificate89H8Core.score334_21, Erdos23Certificate89H8Core.score334_22, Erdos23Certificate89H8Core.score334_23, Erdos23Certificate89H8Core.score334_24, Erdos23Certificate89H8Core.score334_25, Erdos23Certificate89H8Core.score334_26, Erdos23Certificate89H8Core.score334_27]
  decide +kernel

end Erdos23Certificate89H8
