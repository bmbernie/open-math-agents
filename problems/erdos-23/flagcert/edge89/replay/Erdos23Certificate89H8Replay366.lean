import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B366 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 70, 9, 17, 0]

def tags366_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK366_2 : checkFootprintTags B366 2 tags366_2 = true := by decide +kernel
theorem labelsOK366_2 : checkTagLabels models2 tags366_2 = true := by decide +kernel

def tags366_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (0, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK366_3 : checkFootprintTags B366 3 tags366_3 = true := by decide +kernel
theorem labelsOK366_3 : checkTagLabels models3 tags366_3 = true := by decide +kernel

def tags366_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 6, 4, 5]), (1, [0, 5, 4, 7]), (3, [6, 0, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (3, [4, 1, 6, 5]), (1, [1, 4, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (1, [2, 4, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (12, [3, 4, 6, 5]), (1, [3, 5, 4, 7]), (1, [4, 6, 3, 7]), (1, [3, 5, 6, 7]), (1, [4, 6, 5, 7])]
theorem tagsOK366_4 : checkFootprintTags B366 4 tags366_4 = true := by decide +kernel
theorem labelsOK366_4 : checkTagLabels models4 tags366_4 = true := by decide +kernel

def tags366_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (94, [0, 3, 1, 2, 6, 7]), (1246, [0, 4, 1, 2, 6, 5]), (94, [0, 4, 1, 2, 5, 7]), (222, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (3448, [0, 3, 4, 1, 6, 5]), (94, [1, 5, 0, 3, 4, 7]), (94, [1, 6, 0, 4, 3, 7]), (94, [0, 3, 1, 5, 6, 7]), (94, [0, 4, 1, 6, 5, 7]), (3448, [0, 3, 4, 2, 6, 5]), (94, [2, 5, 0, 3, 4, 7]), (94, [2, 6, 0, 4, 3, 7]), (94, [0, 3, 2, 5, 6, 7]), (94, [0, 4, 2, 6, 5, 7]), (86, [5, 6, 0, 4, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (94, [3, 4, 1, 2, 5, 7]), (94, [4, 3, 1, 2, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (11, [4, 1, 2, 6, 5, 7]), (86, [3, 4, 1, 6, 5, 7]), (86, [3, 4, 2, 6, 5, 7])]
theorem tagsOK366_6 : checkFootprintTags B366 6 tags366_6 = true := by decide +kernel
theorem labelsOK366_6 : checkTagLabels models6 tags366_6 = true := by decide +kernel


theorem score366_0 : Erdos23Certificate89H8.block0 B366 = (-21796682915108344320000000000000) := by decide +kernel


theorem score366_1 : fastTagged1 B366 tags366_4 + 0 = (-356007733264569728468910833280) := by decide +kernel


theorem score366_2 : Erdos23Certificate89H8.independentPairScore B366 + (tg3 B366 tags366_6 + 0) = (0) := by decide +kernel


theorem score366_3 : fastTagged4 B366 tags366_4 + 0 = (-653667125093166920997356208960) := by decide +kernel


theorem score366_4 : taggedBlock4 B366 tags366_6 = (-10237751177724492019326191232000) := by decide +kernel


theorem score366_5 : Erdos23Certificate89H8.block5 B366 = (-1016734010834868480000000000000) := by decide +kernel


theorem score366_6 : taggedBlock6 B366 tags366_6 = (-5075916049193171568529429440000) := by decide +kernel


theorem score366_7 : taggedBlock7 B366 tags366_6 = (0) := by decide +kernel


theorem score366_8 : fastTagged15 B366 tags366_4 + 0 = (-13000897694275170228332947215360) := by decide +kernel


theorem score366_9 : taggedBlock9 B366 tags366_6 = (5579534788242750720000000000000) := by decide +kernel


theorem score366_10 : fastTagged21 B366 tags366_4 + 0 = (-6977643972405680564321815249920) := by decide +kernel


theorem score366_11 : taggedBlock11 B366 tags366_6 = (819632474731445760000000000000) := by decide +kernel


theorem score366_12 : taggedBlock12 B366 tags366_6 = (0) := by decide +kernel


theorem score366_13 : fastTagged29 B366 tags366_3 + 0 = (-2308993843231566003513369600) := by decide +kernel


theorem score366_14 : fastTagged30 B366 tags366_4 + 0 = (18402133741483657584194760821760) := by decide +kernel


theorem score366_15 : fastTagged31 B366 tags366_4 + 0 = (-5400458511354346686530132513280) := by decide +kernel


theorem score366_16 : taggedBlock16 B366 tags366_6 = (-194812387828248960000000000000) := by decide +kernel


theorem score366_17 : fastTagged37 B366 tags366_3 + 0 = (-19683166089541766908223825913600) := by decide +kernel


theorem score366_18 : taggedBlock18 B366 tags366_6 = (769300560732432960000000000000) := by decide +kernel


theorem score366_19 : fastTagged43 B366 tags366_4 + 0 = (2063952704496320870338377089280) := by decide +kernel


theorem score366_20 : taggedBlock20 B366 tags366_6 = (86854218199436983680000000000000) := by decide +kernel


theorem score366_21 : fastTagged48 B366 tags366_3 + 0 = (-5608875705441855914859949449600) := by decide +kernel


theorem score366_22 : fastTagged49 B366 tags366_2 + 0 = (-6602239279566184929120252576000) := by decide +kernel


theorem score366_23 : taggedBlock23 B366 tags366_6 = (0) := by decide +kernel


theorem score366_24 : fastTagged51 B366 tags366_2 + 0 = (1081905347770037919066774528000) := by decide +kernel


theorem score366_25 : Erdos23Certificate89H8.block25 B366 = (-18605160216009037440000000000000) := by decide +kernel


theorem score366_26 : taggedBlock26 B366 tags366_6 = (0) := by decide +kernel


theorem score366_27 : Erdos23Certificate89H8.compressedBlock27 B366 = (-489730990613135040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked366 : score (Erdos23Enumeration.matrix 8 0x8a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B366 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B366 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B366 x y = Erdos23Certificate89H8Core.B366 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B366 symmetric Erdos23Certificate89H8Core.tags366_2  Erdos23Certificate89H8Core.tags366_3  Erdos23Certificate89H8Core.tags366_4  Erdos23Certificate89H8Core.tags366_6
    Erdos23Certificate89H8Core.tagsOK366_2 Erdos23Certificate89H8Core.labelsOK366_2 Erdos23Certificate89H8Core.tagsOK366_3 Erdos23Certificate89H8Core.labelsOK366_3 Erdos23Certificate89H8Core.tagsOK366_4 Erdos23Certificate89H8Core.labelsOK366_4 Erdos23Certificate89H8Core.tagsOK366_6 Erdos23Certificate89H8Core.labelsOK366_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score366_0, Erdos23Certificate89H8Core.score366_1, Erdos23Certificate89H8Core.score366_2, Erdos23Certificate89H8Core.score366_3, Erdos23Certificate89H8Core.score366_4, Erdos23Certificate89H8Core.score366_5, Erdos23Certificate89H8Core.score366_6, Erdos23Certificate89H8Core.score366_7, Erdos23Certificate89H8Core.score366_8, Erdos23Certificate89H8Core.score366_9, Erdos23Certificate89H8Core.score366_10, Erdos23Certificate89H8Core.score366_11, Erdos23Certificate89H8Core.score366_12, Erdos23Certificate89H8Core.score366_13, Erdos23Certificate89H8Core.score366_14, Erdos23Certificate89H8Core.score366_15, Erdos23Certificate89H8Core.score366_16, Erdos23Certificate89H8Core.score366_17, Erdos23Certificate89H8Core.score366_18, Erdos23Certificate89H8Core.score366_19, Erdos23Certificate89H8Core.score366_20, Erdos23Certificate89H8Core.score366_21, Erdos23Certificate89H8Core.score366_22, Erdos23Certificate89H8Core.score366_23, Erdos23Certificate89H8Core.score366_24, Erdos23Certificate89H8Core.score366_25, Erdos23Certificate89H8Core.score366_26, Erdos23Certificate89H8Core.score366_27]
  decide +kernel

end Erdos23Certificate89H8
