import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B372 : Matrix 8 := fromRows 8 #[102, 153, 25, 38, 70, 137, 17, 34]

def tags372_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (1, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK372_2 : checkFootprintTags B372 2 tags372_2 = true := by decide +kernel
theorem labelsOK372_2 : checkTagLabels models2 tags372_2 = true := by decide +kernel

def tags372_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [1, 0, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (3, [6, 0, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (3, [5, 0, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (1, [1, 7, 2]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (3, [1, 3, 7]), (1, [1, 4, 5]), (3, [4, 1, 6]), (3, [1, 4, 7]), (0, [1, 5, 6]), (3, [7, 1, 5]), (1, [1, 7, 6]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (1, [5, 7, 2]), (0, [2, 6, 7]), (1, [3, 5, 4]), (1, [4, 6, 3]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 6, 5]), (1, [5, 7, 4]), (1, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK372_3 : checkFootprintTags B372 3 tags372_3 = true := by decide +kernel
theorem labelsOK372_3 : checkTagLabels models3 tags372_3 = true := by decide +kernel

def tags372_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (13, [0, 1, 7, 2]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (11, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (30, [0, 4, 1, 6]), (11, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (30, [0, 7, 1, 5]), (13, [0, 1, 7, 6]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (30, [0, 4, 2, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (13, [0, 5, 7, 2]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (3, [6, 0, 4, 3]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (11, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (13, [0, 6, 4, 5]), (3, [5, 0, 7, 4]), (3, [6, 0, 4, 7]), (13, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (13, [1, 3, 2, 7]), (3, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (13, [1, 4, 2, 7]), (0, [1, 2, 5, 6]), (3, [7, 1, 5, 2]), (1, [1, 7, 2, 6]), (13, [1, 3, 5, 4]), (13, [1, 4, 6, 3]), (11, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (30, [1, 5, 3, 7]), (3, [1, 3, 7, 6]), (3, [4, 1, 6, 5]), (13, [1, 7, 5, 4]), (13, [1, 4, 6, 7]), (3, [7, 1, 5, 6]), (13, [2, 3, 5, 4]), (13, [2, 4, 6, 3]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (13, [3, 5, 7, 2]), (1, [2, 3, 6, 7]), (3, [4, 2, 6, 5]), (12, [2, 5, 7, 4]), (3, [4, 2, 6, 7]), (1, [5, 7, 2, 6]), (12, [3, 4, 6, 5]), (3, [5, 3, 7, 4]), (1, [4, 6, 3, 7]), (3, [5, 3, 7, 6]), (12, [4, 5, 7, 6])]
theorem tagsOK372_4 : checkFootprintTags B372 4 tags372_4 = true := by decide +kernel
theorem labelsOK372_4 : checkTagLabels models4 tags372_4 = true := by decide +kernel

def tags372_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3576, [0, 4, 3, 1, 2, 6]), (1246, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (3576, [0, 3, 7, 1, 5, 2]), (1197, [0, 1, 3, 2, 7, 6]), (1246, [0, 4, 1, 2, 6, 5]), (3448, [0, 4, 7, 1, 5, 2]), (3302, [0, 4, 1, 7, 2, 6]), (1118, [0, 7, 1, 5, 2, 6]), (3448, [0, 3, 4, 1, 6, 5]), (1246, [1, 5, 0, 3, 7, 4]), (1118, [1, 6, 0, 4, 3, 7]), (3302, [1, 5, 0, 6, 3, 7]), (3448, [0, 4, 7, 1, 5, 6]), (3448, [0, 3, 4, 2, 6, 5]), (1182, [2, 5, 0, 3, 7, 4]), (94, [2, 6, 0, 4, 3, 7]), (1197, [0, 5, 3, 2, 7, 6]), (3298, [0, 4, 5, 7, 2, 6]), (1110, [5, 6, 0, 4, 3, 7]), (1182, [3, 4, 1, 2, 6, 5]), (3448, [1, 2, 5, 3, 7, 4]), (1197, [1, 4, 2, 3, 6, 7]), (94, [3, 7, 1, 5, 2, 6]), (1110, [4, 7, 1, 5, 2, 6]), (3298, [1, 5, 4, 6, 3, 7]), (1196, [4, 5, 3, 2, 7, 6])]
theorem tagsOK372_6 : checkFootprintTags B372 6 tags372_6 = true := by decide +kernel
theorem labelsOK372_6 : checkTagLabels models6 tags372_6 = true := by decide +kernel


theorem score372_0 : Erdos23Certificate89H8.block0 B372 = (-47540796594370168320000000000000) := by decide +kernel


theorem score372_1 : fastTagged1 B372 tags372_4 + 0 = (-7039495015838853306951362008320) := by decide +kernel


theorem score372_2 : Erdos23Certificate89H8.independentPairScore B372 + (tg3 B372 tags372_6 + 0) = (0) := by decide +kernel


theorem score372_3 : fastTagged4 B372 tags372_4 + 0 = (309490775119096507894815359040) := by decide +kernel


theorem score372_4 : taggedBlock4 B372 tags372_6 = (-17119534700027877651934069824000) := by decide +kernel


theorem score372_5 : Erdos23Certificate89H8.block5 B372 = (-1748674497794273280000000000000) := by decide +kernel


theorem score372_6 : taggedBlock6 B372 tags372_6 = (60892023606696501703710234624000) := by decide +kernel


theorem score372_7 : taggedBlock7 B372 tags372_6 = (0) := by decide +kernel


theorem score372_8 : fastTagged15 B372 tags372_4 + 0 = (-28237923811157017023323511851520) := by decide +kernel


theorem score372_9 : taggedBlock9 B372 tags372_6 = (34524904938115838400000000000000) := by decide +kernel


theorem score372_10 : fastTagged21 B372 tags372_4 + 0 = (6282472256651036553296199816960) := by decide +kernel


theorem score372_11 : taggedBlock11 B372 tags372_6 = (32531853068023584525237453312000) := by decide +kernel


theorem score372_12 : taggedBlock12 B372 tags372_6 = (21418204453869038307164874432000) := by decide +kernel


theorem score372_13 : fastTagged29 B372 tags372_3 + 0 = (1076746133783071014651768441600) := by decide +kernel


theorem score372_14 : fastTagged30 B372 tags372_4 + 0 = (2843703103856006006453343859200) := by decide +kernel


theorem score372_15 : fastTagged31 B372 tags372_4 + 0 = (-8902237323587288116186997030400) := by decide +kernel


theorem score372_16 : taggedBlock16 B372 tags372_6 = (95498570351479680000000000000) := by decide +kernel


theorem score372_17 : fastTagged37 B372 tags372_3 + 0 = (-14245100565983840988201798662400) := by decide +kernel


theorem score372_18 : taggedBlock18 B372 tags372_6 = (-2120103479468620800000000000000) := by decide +kernel


theorem score372_19 : fastTagged43 B372 tags372_4 + 0 = (-1167621386198315544309608847360) := by decide +kernel


theorem score372_20 : taggedBlock20 B372 tags372_6 = (-2149158053730441600000000000000) := by decide +kernel


theorem score372_21 : fastTagged48 B372 tags372_3 + 0 = (5206094980573364893041722572800) := by decide +kernel


theorem score372_22 : fastTagged49 B372 tags372_2 + 0 = (-7551663364620783410644414080000) := by decide +kernel


theorem score372_23 : taggedBlock23 B372 tags372_6 = (510303977034888960000000000000) := by decide +kernel


theorem score372_24 : fastTagged51 B372 tags372_2 + 0 = (-1011113536607900956777705804800) := by decide +kernel


theorem score372_25 : Erdos23Certificate89H8.block25 B372 = (-27297353610465878016000000000000) := by decide +kernel


theorem score372_26 : taggedBlock26 B372 tags372_6 = (0) := by decide +kernel


theorem score372_27 : Erdos23Certificate89H8.compressedBlock27 B372 = (309113278627950720000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked372 : score (Erdos23Enumeration.matrix 8 0x448a5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B372 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B372 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B372 x y = Erdos23Certificate89H8Core.B372 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B372 symmetric Erdos23Certificate89H8Core.tags372_2  Erdos23Certificate89H8Core.tags372_3  Erdos23Certificate89H8Core.tags372_4  Erdos23Certificate89H8Core.tags372_6
    Erdos23Certificate89H8Core.tagsOK372_2 Erdos23Certificate89H8Core.labelsOK372_2 Erdos23Certificate89H8Core.tagsOK372_3 Erdos23Certificate89H8Core.labelsOK372_3 Erdos23Certificate89H8Core.tagsOK372_4 Erdos23Certificate89H8Core.labelsOK372_4 Erdos23Certificate89H8Core.tagsOK372_6 Erdos23Certificate89H8Core.labelsOK372_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score372_0, Erdos23Certificate89H8Core.score372_1, Erdos23Certificate89H8Core.score372_2, Erdos23Certificate89H8Core.score372_3, Erdos23Certificate89H8Core.score372_4, Erdos23Certificate89H8Core.score372_5, Erdos23Certificate89H8Core.score372_6, Erdos23Certificate89H8Core.score372_7, Erdos23Certificate89H8Core.score372_8, Erdos23Certificate89H8Core.score372_9, Erdos23Certificate89H8Core.score372_10, Erdos23Certificate89H8Core.score372_11, Erdos23Certificate89H8Core.score372_12, Erdos23Certificate89H8Core.score372_13, Erdos23Certificate89H8Core.score372_14, Erdos23Certificate89H8Core.score372_15, Erdos23Certificate89H8Core.score372_16, Erdos23Certificate89H8Core.score372_17, Erdos23Certificate89H8Core.score372_18, Erdos23Certificate89H8Core.score372_19, Erdos23Certificate89H8Core.score372_20, Erdos23Certificate89H8Core.score372_21, Erdos23Certificate89H8Core.score372_22, Erdos23Certificate89H8Core.score372_23, Erdos23Certificate89H8Core.score372_24, Erdos23Certificate89H8Core.score372_25, Erdos23Certificate89H8Core.score372_26, Erdos23Certificate89H8Core.score372_27]
  decide +kernel

end Erdos23Certificate89H8
