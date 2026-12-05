import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B379 : Matrix 8 := fromRows 8 #[38, 25, 25, 38, 198, 201, 48, 48]

def tags379_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (1, [4, 7]), (1, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK379_2 : checkFootprintTags B379 2 tags379_2 = true := by decide +kernel
theorem labelsOK379_2 : checkTagLabels models2 tags379_2 = true := by decide +kernel

def tags379_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [4, 6, 0]), (1, [4, 7, 0]), (3, [5, 0, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [4, 1, 7]), (1, [5, 6, 1]), (1, [5, 7, 1]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (3, [4, 2, 7]), (1, [5, 6, 2]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (1, [4, 7, 3]), (3, [5, 3, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (3, [6, 4, 5]), (3, [7, 4, 5]), (3, [4, 6, 7]), (3, [5, 6, 7])]
theorem tagsOK379_3 : checkFootprintTags B379 3 tags379_3 = true := by decide +kernel
theorem labelsOK379_3 : checkTagLabels models3 tags379_3 = true := by decide +kernel

def tags379_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [1, 4, 6, 0]), (13, [1, 4, 7, 0]), (13, [0, 5, 6, 1]), (13, [0, 5, 7, 1]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [2, 4, 6, 0]), (13, [2, 4, 7, 0]), (13, [0, 5, 6, 2]), (13, [0, 5, 7, 2]), (1, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [4, 6, 0, 3]), (1, [4, 7, 0, 3]), (11, [5, 0, 3, 6]), (11, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (13, [5, 6, 4, 0]), (13, [5, 7, 4, 0]), (3, [4, 6, 7, 0]), (11, [5, 0, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (11, [4, 1, 2, 7]), (1, [5, 6, 1, 2]), (1, [5, 7, 1, 2]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (13, [1, 4, 7, 3]), (13, [3, 5, 6, 1]), (13, [3, 5, 7, 1]), (1, [1, 3, 6, 7]), (13, [4, 6, 5, 1]), (13, [4, 7, 5, 1]), (11, [4, 1, 6, 7]), (3, [5, 6, 7, 1]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (13, [2, 4, 7, 3]), (13, [3, 5, 6, 2]), (13, [3, 5, 7, 2]), (1, [2, 3, 6, 7]), (13, [4, 6, 5, 2]), (13, [4, 7, 5, 2]), (11, [4, 2, 6, 7]), (3, [5, 6, 7, 2]), (13, [5, 6, 4, 3]), (13, [5, 7, 4, 3]), (3, [4, 6, 7, 3]), (11, [5, 3, 6, 7]), (30, [4, 5, 6, 7])]
theorem tagsOK379_4 : checkFootprintTags B379 4 tags379_4 = true := by decide +kernel
theorem labelsOK379_4 : checkTagLabels models4 tags379_4 = true := by decide +kernel

def tags379_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 4, 6, 0, 3]), (3302, [1, 2, 4, 7, 0, 3]), (3302, [0, 3, 5, 6, 1, 2]), (3302, [0, 3, 5, 7, 1, 2]), (30, [0, 3, 1, 2, 6, 7]), (3308, [0, 4, 6, 5, 1, 2]), (3308, [0, 4, 7, 5, 1, 2]), (1118, [4, 0, 1, 2, 6, 7]), (1109, [0, 5, 6, 7, 1, 2]), (3308, [1, 5, 6, 4, 0, 3]), (3308, [1, 5, 7, 4, 0, 3]), (1109, [1, 4, 6, 7, 0, 3]), (1118, [5, 1, 0, 3, 6, 7]), (3308, [4, 5, 0, 1, 6, 7]), (3308, [2, 5, 6, 4, 0, 3]), (3308, [2, 5, 7, 4, 0, 3]), (1109, [2, 4, 6, 7, 0, 3]), (1118, [5, 2, 0, 3, 6, 7]), (3308, [4, 5, 0, 2, 6, 7]), (1118, [5, 4, 6, 7, 0, 3]), (3308, [3, 4, 6, 5, 1, 2]), (3308, [3, 4, 7, 5, 1, 2]), (1118, [4, 3, 1, 2, 6, 7]), (1109, [3, 5, 6, 7, 1, 2]), (1118, [4, 5, 6, 7, 1, 2]), (3308, [4, 5, 3, 1, 6, 7]), (3308, [4, 5, 3, 2, 6, 7])]
theorem tagsOK379_6 : checkFootprintTags B379 6 tags379_6 = true := by decide +kernel
theorem labelsOK379_6 : checkTagLabels models6 tags379_6 = true := by decide +kernel


theorem score379_0 : Erdos23Certificate89H8.block0 B379 = (-47540796594370168320000000000000) := by decide +kernel


theorem score379_1 : fastTagged1 B379 tags379_4 + 0 = (0) := by decide +kernel


theorem score379_2 : Erdos23Certificate89H8.independentPairScore B379 + (tg3 B379 tags379_6 + 0) = (0) := by decide +kernel


theorem score379_3 : fastTagged4 B379 tags379_4 + 0 = (-1164873637271156759873790420480) := by decide +kernel


theorem score379_4 : taggedBlock4 B379 tags379_6 = (-5289452826487658206168900032000) := by decide +kernel


theorem score379_5 : Erdos23Certificate89H8.block5 B379 = (3237990452548346880000000000000) := by decide +kernel


theorem score379_6 : taggedBlock6 B379 tags379_6 = (-69921740584634400000000000000000) := by decide +kernel


theorem score379_7 : taggedBlock7 B379 tags379_6 = (0) := by decide +kernel


theorem score379_8 : fastTagged15 B379 tags379_4 + 0 = (46398072348876682868509206109440) := by decide +kernel


theorem score379_9 : taggedBlock9 B379 tags379_6 = (-24277767468738981120000000000000) := by decide +kernel


theorem score379_10 : fastTagged21 B379 tags379_4 + 0 = (-4307111932291352238890711715840) := by decide +kernel


theorem score379_11 : taggedBlock11 B379 tags379_6 = (0) := by decide +kernel


theorem score379_12 : taggedBlock12 B379 tags379_6 = (124364730101420793600000000000000) := by decide +kernel


theorem score379_13 : fastTagged29 B379 tags379_3 + 0 = (-5062974717138546894344969587200) := by decide +kernel


theorem score379_14 : fastTagged30 B379 tags379_4 + 0 = (-14210487165885934031695010350080) := by decide +kernel


theorem score379_15 : fastTagged31 B379 tags379_4 + 0 = (-12096928275243128243486734648320) := by decide +kernel


theorem score379_16 : taggedBlock16 B379 tags379_6 = (-406353166898152320000000000000) := by decide +kernel


theorem score379_17 : fastTagged37 B379 tags379_3 + 0 = (8503982859694265377139414016000) := by decide +kernel


theorem score379_18 : taggedBlock18 B379 tags379_6 = (0) := by decide +kernel


theorem score379_19 : fastTagged43 B379 tags379_4 + 0 = (26105772682420823883945506088960) := by decide +kernel


theorem score379_20 : taggedBlock20 B379 tags379_6 = (0) := by decide +kernel


theorem score379_21 : fastTagged48 B379 tags379_3 + 0 = (3249040446499019123470161350400) := by decide +kernel


theorem score379_22 : fastTagged49 B379 tags379_2 + 0 = (1962233790968246327668426752000) := by decide +kernel


theorem score379_23 : taggedBlock23 B379 tags379_6 = (-5394642042940254720000000000000) := by decide +kernel


theorem score379_24 : fastTagged51 B379 tags379_2 + 0 = (1739166981653122857511211289600) := by decide +kernel


theorem score379_25 : Erdos23Certificate89H8.block25 B379 = (-12449538764143455744000000000000) := by decide +kernel


theorem score379_26 : taggedBlock26 B379 tags379_6 = (0) := by decide +kernel


theorem score379_27 : Erdos23Certificate89H8.compressedBlock27 B379 = (-13537025065514079360000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked379 : score (Erdos23Enumeration.matrix 8 0x61825b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B379 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B379 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B379 x y = Erdos23Certificate89H8Core.B379 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B379 symmetric Erdos23Certificate89H8Core.tags379_2  Erdos23Certificate89H8Core.tags379_3  Erdos23Certificate89H8Core.tags379_4  Erdos23Certificate89H8Core.tags379_6
    Erdos23Certificate89H8Core.tagsOK379_2 Erdos23Certificate89H8Core.labelsOK379_2 Erdos23Certificate89H8Core.tagsOK379_3 Erdos23Certificate89H8Core.labelsOK379_3 Erdos23Certificate89H8Core.tagsOK379_4 Erdos23Certificate89H8Core.labelsOK379_4 Erdos23Certificate89H8Core.tagsOK379_6 Erdos23Certificate89H8Core.labelsOK379_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score379_0, Erdos23Certificate89H8Core.score379_1, Erdos23Certificate89H8Core.score379_2, Erdos23Certificate89H8Core.score379_3, Erdos23Certificate89H8Core.score379_4, Erdos23Certificate89H8Core.score379_5, Erdos23Certificate89H8Core.score379_6, Erdos23Certificate89H8Core.score379_7, Erdos23Certificate89H8Core.score379_8, Erdos23Certificate89H8Core.score379_9, Erdos23Certificate89H8Core.score379_10, Erdos23Certificate89H8Core.score379_11, Erdos23Certificate89H8Core.score379_12, Erdos23Certificate89H8Core.score379_13, Erdos23Certificate89H8Core.score379_14, Erdos23Certificate89H8Core.score379_15, Erdos23Certificate89H8Core.score379_16, Erdos23Certificate89H8Core.score379_17, Erdos23Certificate89H8Core.score379_18, Erdos23Certificate89H8Core.score379_19, Erdos23Certificate89H8Core.score379_20, Erdos23Certificate89H8Core.score379_21, Erdos23Certificate89H8Core.score379_22, Erdos23Certificate89H8Core.score379_23, Erdos23Certificate89H8Core.score379_24, Erdos23Certificate89H8Core.score379_25, Erdos23Certificate89H8Core.score379_26, Erdos23Certificate89H8Core.score379_27]
  decide +kernel

end Erdos23Certificate89H8
