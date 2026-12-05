import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B351 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 134, 134, 137, 112]

def tags351_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (1, [4, 7]), (0, [5, 6]), (1, [5, 7]), (1, [6, 7])]
theorem tagsOK351_2 : checkFootprintTags B351 2 tags351_2 = true := by decide +kernel
theorem labelsOK351_2 : checkTagLabels models2 tags351_2 = true := by decide +kernel

def tags351_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (1, [4, 7, 0]), (1, [0, 6, 5]), (1, [5, 7, 0]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [4, 1, 7]), (1, [1, 5, 6]), (3, [5, 1, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (3, [4, 2, 7]), (1, [2, 5, 6]), (3, [5, 2, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (1, [3, 6, 4]), (1, [4, 7, 3]), (1, [3, 6, 5]), (1, [5, 7, 3]), (3, [6, 3, 7]), (0, [4, 5, 6]), (3, [7, 4, 5]), (3, [7, 4, 6]), (3, [7, 5, 6])]
theorem tagsOK351_3 : checkFootprintTags B351 3 tags351_3 = true := by decide +kernel
theorem labelsOK351_3 : checkTagLabels models3 tags351_3 = true := by decide +kernel

def tags351_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (13, [1, 4, 7, 0]), (13, [0, 1, 5, 6]), (13, [1, 5, 7, 0]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (13, [2, 4, 7, 0]), (13, [0, 2, 5, 6]), (13, [2, 5, 7, 0]), (13, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (1, [4, 7, 0, 3]), (3, [6, 0, 3, 5]), (1, [5, 7, 0, 3]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (3, [7, 4, 5, 0]), (13, [6, 7, 4, 0]), (13, [6, 7, 5, 0]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (11, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (13, [1, 4, 7, 3]), (13, [1, 3, 6, 5]), (13, [1, 5, 7, 3]), (13, [3, 6, 7, 1]), (3, [1, 4, 5, 6]), (30, [1, 7, 4, 5]), (13, [4, 7, 6, 1]), (13, [5, 7, 6, 1]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (13, [2, 4, 7, 3]), (13, [2, 3, 6, 5]), (13, [2, 5, 7, 3]), (13, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (30, [2, 7, 4, 5]), (13, [4, 7, 6, 2]), (13, [5, 7, 6, 2]), (1, [3, 6, 4, 5]), (3, [7, 4, 5, 3]), (13, [6, 7, 4, 3]), (13, [6, 7, 5, 3]), (11, [7, 4, 5, 6])]
theorem tagsOK351_4 : checkFootprintTags B351 4 tags351_4 = true := by decide +kernel
theorem labelsOK351_4 : checkTagLabels models4 tags351_4 = true := by decide +kernel

def tags351_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 4, 7, 0, 3]), (3576, [0, 3, 5, 1, 2, 6]), (3302, [1, 2, 5, 7, 0, 3]), (3302, [0, 3, 6, 7, 1, 2]), (3302, [1, 2, 0, 6, 4, 5]), (3576, [1, 2, 7, 4, 5, 0]), (3308, [0, 4, 7, 6, 1, 2]), (3308, [0, 5, 7, 6, 1, 2]), (1118, [1, 6, 0, 3, 4, 5]), (1118, [1, 7, 4, 5, 0, 3]), (3308, [1, 6, 7, 4, 0, 3]), (3308, [1, 6, 7, 5, 0, 3]), (3308, [1, 7, 6, 0, 4, 5]), (1118, [2, 6, 0, 3, 4, 5]), (1118, [2, 7, 4, 5, 0, 3]), (3308, [2, 6, 7, 4, 0, 3]), (3308, [2, 6, 7, 5, 0, 3]), (3308, [2, 7, 6, 0, 4, 5]), (1109, [6, 7, 4, 5, 0, 3]), (3302, [1, 2, 3, 6, 4, 5]), (3576, [1, 2, 7, 4, 5, 3]), (3308, [3, 4, 7, 6, 1, 2]), (3308, [3, 5, 7, 6, 1, 2]), (3302, [4, 5, 7, 6, 1, 2]), (3308, [1, 7, 6, 3, 4, 5]), (3308, [2, 7, 6, 3, 4, 5])]
theorem tagsOK351_6 : checkFootprintTags B351 6 tags351_6 = true := by decide +kernel
theorem labelsOK351_6 : checkTagLabels models6 tags351_6 = true := by decide +kernel


theorem score351_0 : Erdos23Certificate89H8.block0 B351 = (-60412853434001080320000000000000) := by decide +kernel


theorem score351_1 : fastTagged1 B351 tags351_4 + 0 = (0) := by decide +kernel


theorem score351_2 : Erdos23Certificate89H8.independentPairScore B351 + (tg3 B351 tags351_6 + 0) = (0) := by decide +kernel


theorem score351_3 : fastTagged4 B351 tags351_4 + 0 = (711835604335152112282266455040) := by decide +kernel


theorem score351_4 : taggedBlock4 B351 tags351_6 = (4287096560157031697603256576000) := by decide +kernel


theorem score351_5 : Erdos23Certificate89H8.block5 B351 = (5639678735233213440000000000000) := by decide +kernel


theorem score351_6 : taggedBlock6 B351 tags351_6 = (132012246223789747200000000000000) := by decide +kernel


theorem score351_7 : taggedBlock7 B351 tags351_6 = (0) := by decide +kernel


theorem score351_8 : fastTagged15 B351 tags351_4 + 0 = (-44612453324611165463195098222080) := by decide +kernel


theorem score351_9 : taggedBlock9 B351 tags351_6 = (-4266678904375789440000000000000) := by decide +kernel


theorem score351_10 : fastTagged21 B351 tags351_4 + 0 = (7642714281593438793674257781760) := by decide +kernel


theorem score351_11 : taggedBlock11 B351 tags351_6 = (0) := by decide +kernel


theorem score351_12 : taggedBlock12 B351 tags351_6 = (-56394869946084552960000000000000) := by decide +kernel


theorem score351_13 : fastTagged29 B351 tags351_3 + 0 = (9688353406850063472966322329600) := by decide +kernel


theorem score351_14 : fastTagged30 B351 tags351_4 + 0 = (2679938677937922806539546030080) := by decide +kernel


theorem score351_15 : fastTagged31 B351 tags351_4 + 0 = (20853803612070224573530111941120) := by decide +kernel


theorem score351_16 : taggedBlock16 B351 tags351_6 = (0) := by decide +kernel


theorem score351_17 : fastTagged37 B351 tags351_3 + 0 = (16299263254362287205539536819200) := by decide +kernel


theorem score351_18 : taggedBlock18 B351 tags351_6 = (0) := by decide +kernel


theorem score351_19 : fastTagged43 B351 tags351_4 + 0 = (-13102259709222078499947909749760) := by decide +kernel


theorem score351_20 : taggedBlock20 B351 tags351_6 = (39834232185723655680000000000000) := by decide +kernel


theorem score351_21 : fastTagged48 B351 tags351_3 + 0 = (-1420981208241745050208266604800) := by decide +kernel


theorem score351_22 : fastTagged49 B351 tags351_2 + 0 = (207667207680768548742839040000) := by decide +kernel


theorem score351_23 : taggedBlock23 B351 tags351_6 = (-1749613635548190720000000000000) := by decide +kernel


theorem score351_24 : fastTagged51 B351 tags351_2 + 0 = (2498072673233811646549551744000) := by decide +kernel


theorem score351_25 : Erdos23Certificate89H8.block25 B351 = (-6230897255916039168000000000000) := by decide +kernel


theorem score351_26 : taggedBlock26 B351 tags351_6 = (0) := by decide +kernel


theorem score351_27 : Erdos23Certificate89H8.compressedBlock27 B351 = (-54272868625738224000000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked351 : score (Erdos23Enumeration.matrix 8 0xe0499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B351 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B351 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B351 x y = Erdos23Certificate89H8Core.B351 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B351 symmetric Erdos23Certificate89H8Core.tags351_2  Erdos23Certificate89H8Core.tags351_3  Erdos23Certificate89H8Core.tags351_4  Erdos23Certificate89H8Core.tags351_6
    Erdos23Certificate89H8Core.tagsOK351_2 Erdos23Certificate89H8Core.labelsOK351_2 Erdos23Certificate89H8Core.tagsOK351_3 Erdos23Certificate89H8Core.labelsOK351_3 Erdos23Certificate89H8Core.tagsOK351_4 Erdos23Certificate89H8Core.labelsOK351_4 Erdos23Certificate89H8Core.tagsOK351_6 Erdos23Certificate89H8Core.labelsOK351_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score351_0, Erdos23Certificate89H8Core.score351_1, Erdos23Certificate89H8Core.score351_2, Erdos23Certificate89H8Core.score351_3, Erdos23Certificate89H8Core.score351_4, Erdos23Certificate89H8Core.score351_5, Erdos23Certificate89H8Core.score351_6, Erdos23Certificate89H8Core.score351_7, Erdos23Certificate89H8Core.score351_8, Erdos23Certificate89H8Core.score351_9, Erdos23Certificate89H8Core.score351_10, Erdos23Certificate89H8Core.score351_11, Erdos23Certificate89H8Core.score351_12, Erdos23Certificate89H8Core.score351_13, Erdos23Certificate89H8Core.score351_14, Erdos23Certificate89H8Core.score351_15, Erdos23Certificate89H8Core.score351_16, Erdos23Certificate89H8Core.score351_17, Erdos23Certificate89H8Core.score351_18, Erdos23Certificate89H8Core.score351_19, Erdos23Certificate89H8Core.score351_20, Erdos23Certificate89H8Core.score351_21, Erdos23Certificate89H8Core.score351_22, Erdos23Certificate89H8Core.score351_23, Erdos23Certificate89H8Core.score351_24, Erdos23Certificate89H8Core.score351_25, Erdos23Certificate89H8Core.score351_26, Erdos23Certificate89H8Core.score351_27]
  decide +kernel

end Erdos23Certificate89H8
