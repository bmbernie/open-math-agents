import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B349 : Matrix 8 := fromRows 8 #[70, 185, 57, 70, 6, 6, 137, 66]

def tags349_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK349_2 : checkFootprintTags B349 2 tags349_2 = true := by decide +kernel
theorem labelsOK349_2 : checkTagLabels models2 tags349_2 = true := by decide +kernel

def tags349_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (3, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (3, [1, 4, 7]), (1, [1, 5, 6]), (3, [1, 5, 7]), (3, [7, 1, 6]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (3, [6, 3, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK349_3 : checkFootprintTags B349 3 tags349_3 = true := by decide +kernel
theorem labelsOK349_3 : checkTagLabels models3 tags349_3 = true := by decide +kernel

def tags349_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (11, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (11, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (11, [1, 0, 5, 7]), (30, [0, 7, 1, 6]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (3, [6, 0, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (3, [5, 1, 2, 6]), (13, [1, 5, 2, 7]), (3, [7, 1, 6, 2]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (11, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (11, [1, 3, 5, 7]), (30, [1, 6, 3, 7]), (3, [1, 4, 5, 6]), (11, [1, 4, 5, 7]), (13, [1, 7, 6, 4]), (13, [1, 7, 6, 5]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (3, [2, 3, 4, 7]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (13, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (3, [6, 3, 7, 4]), (3, [6, 3, 7, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK349_4 : checkFootprintTags B349 4 tags349_4 = true := by decide +kernel
theorem labelsOK349_4 : checkTagLabels models4 tags349_4 = true := by decide +kernel

def tags349_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 5, 1, 2, 6]), (1246, [1, 2, 0, 3, 5, 7]), (3576, [0, 3, 7, 1, 6, 2]), (3302, [1, 2, 0, 6, 4, 5]), (1246, [1, 2, 0, 4, 5, 7]), (3448, [0, 4, 7, 1, 6, 2]), (3448, [0, 5, 7, 1, 6, 2]), (1118, [1, 6, 0, 3, 4, 5]), (1099, [1, 0, 3, 4, 5, 7]), (1246, [1, 6, 0, 3, 7, 4]), (1246, [1, 6, 0, 3, 7, 5]), (1118, [1, 6, 0, 7, 4, 5]), (1118, [2, 6, 0, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (1182, [2, 6, 0, 3, 7, 4]), (1182, [2, 6, 0, 3, 7, 5]), (1110, [2, 6, 0, 7, 4, 5]), (11, [6, 0, 3, 7, 4, 5]), (3302, [1, 2, 3, 6, 4, 5]), (1246, [1, 2, 3, 4, 5, 7]), (3448, [1, 2, 6, 3, 7, 4]), (3448, [1, 2, 6, 3, 7, 5]), (3298, [1, 2, 7, 6, 4, 5]), (1118, [1, 6, 3, 7, 4, 5]), (1110, [2, 6, 3, 7, 4, 5])]
theorem tagsOK349_6 : checkFootprintTags B349 6 tags349_6 = true := by decide +kernel
theorem labelsOK349_6 : checkTagLabels models6 tags349_6 = true := by decide +kernel


theorem score349_0 : Erdos23Certificate89H8.block0 B349 = (-47540796594370168320000000000000) := by decide +kernel


theorem score349_1 : fastTagged1 B349 tags349_4 + 0 = (-1982228413802581248519690478080) := by decide +kernel


theorem score349_2 : Erdos23Certificate89H8.independentPairScore B349 + (tg3 B349 tags349_6 + 0) = (0) := by decide +kernel


theorem score349_3 : fastTagged4 B349 tags349_4 + 0 = (-372044846971452019460955699840) := by decide +kernel


theorem score349_4 : taggedBlock4 B349 tags349_6 = (24975438893904129797327071680000) := by decide +kernel


theorem score349_5 : Erdos23Certificate89H8.block5 B349 = (-1054064736553086720000000000000) := by decide +kernel


theorem score349_6 : taggedBlock6 B349 tags349_6 = (-25929388236354296539027488768000) := by decide +kernel


theorem score349_7 : taggedBlock7 B349 tags349_6 = (0) := by decide +kernel


theorem score349_8 : fastTagged15 B349 tags349_4 + 0 = (1696251903821201765214959650560) := by decide +kernel


theorem score349_9 : taggedBlock9 B349 tags349_6 = (0) := by decide +kernel


theorem score349_10 : fastTagged21 B349 tags349_4 + 0 = (-1871186212523760233771032957440) := by decide +kernel


theorem score349_11 : taggedBlock11 B349 tags349_6 = (20257789278735158355631020672000) := by decide +kernel


theorem score349_12 : taggedBlock12 B349 tags349_6 = (-13243720605743738880000000000000) := by decide +kernel


theorem score349_13 : fastTagged29 B349 tags349_3 + 0 = (2766296964528349165948111862400) := by decide +kernel


theorem score349_14 : fastTagged30 B349 tags349_4 + 0 = (9810570262017910895257273827840) := by decide +kernel


theorem score349_15 : fastTagged31 B349 tags349_4 + 0 = (-154381591838149397740591077120) := by decide +kernel


theorem score349_16 : taggedBlock16 B349 tags349_6 = (4219047011419289280000000000000) := by decide +kernel


theorem score349_17 : fastTagged37 B349 tags349_3 + 0 = (-13130290567581473001253713436800) := by decide +kernel


theorem score349_18 : taggedBlock18 B349 tags349_6 = (21518580747729542400000000000000) := by decide +kernel


theorem score349_19 : fastTagged43 B349 tags349_4 + 0 = (1213083396558948515945667966720) := by decide +kernel


theorem score349_20 : taggedBlock20 B349 tags349_6 = (-11841998811912339840000000000000) := by decide +kernel


theorem score349_21 : fastTagged48 B349 tags349_3 + 0 = (10399275480775036510240392576000) := by decide +kernel


theorem score349_22 : fastTagged49 B349 tags349_2 + 0 = (-1957619208398802085461183552000) := by decide +kernel


theorem score349_23 : taggedBlock23 B349 tags349_6 = (34955822426889893760000000000000) := by decide +kernel


theorem score349_24 : fastTagged51 B349 tags349_2 + 0 = (9189708672278692633592563200) := by decide +kernel


theorem score349_25 : Erdos23Certificate89H8.block25 B349 = (-12967308886321988352000000000000) := by decide +kernel


theorem score349_26 : taggedBlock26 B349 tags349_6 = (1102166198386545600000000000000) := by decide +kernel


theorem score349_27 : Erdos23Certificate89H8.compressedBlock27 B349 = (-976566306485024640000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked349 : score (Erdos23Enumeration.matrix 8 0x84499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B349 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B349 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B349 x y = Erdos23Certificate89H8Core.B349 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B349 symmetric Erdos23Certificate89H8Core.tags349_2  Erdos23Certificate89H8Core.tags349_3  Erdos23Certificate89H8Core.tags349_4  Erdos23Certificate89H8Core.tags349_6
    Erdos23Certificate89H8Core.tagsOK349_2 Erdos23Certificate89H8Core.labelsOK349_2 Erdos23Certificate89H8Core.tagsOK349_3 Erdos23Certificate89H8Core.labelsOK349_3 Erdos23Certificate89H8Core.tagsOK349_4 Erdos23Certificate89H8Core.labelsOK349_4 Erdos23Certificate89H8Core.tagsOK349_6 Erdos23Certificate89H8Core.labelsOK349_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score349_0, Erdos23Certificate89H8Core.score349_1, Erdos23Certificate89H8Core.score349_2, Erdos23Certificate89H8Core.score349_3, Erdos23Certificate89H8Core.score349_4, Erdos23Certificate89H8Core.score349_5, Erdos23Certificate89H8Core.score349_6, Erdos23Certificate89H8Core.score349_7, Erdos23Certificate89H8Core.score349_8, Erdos23Certificate89H8Core.score349_9, Erdos23Certificate89H8Core.score349_10, Erdos23Certificate89H8Core.score349_11, Erdos23Certificate89H8Core.score349_12, Erdos23Certificate89H8Core.score349_13, Erdos23Certificate89H8Core.score349_14, Erdos23Certificate89H8Core.score349_15, Erdos23Certificate89H8Core.score349_16, Erdos23Certificate89H8Core.score349_17, Erdos23Certificate89H8Core.score349_18, Erdos23Certificate89H8Core.score349_19, Erdos23Certificate89H8Core.score349_20, Erdos23Certificate89H8Core.score349_21, Erdos23Certificate89H8Core.score349_22, Erdos23Certificate89H8Core.score349_23, Erdos23Certificate89H8Core.score349_24, Erdos23Certificate89H8Core.score349_25, Erdos23Certificate89H8Core.score349_26, Erdos23Certificate89H8Core.score349_27]
  decide +kernel

end Erdos23Certificate89H8
