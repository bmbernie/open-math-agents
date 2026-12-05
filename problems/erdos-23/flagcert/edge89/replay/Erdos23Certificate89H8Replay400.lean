import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B400 : Matrix 8 := fromRows 8 #[166, 89, 89, 166, 38, 25, 134, 73]

def tags400_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK400_2 : checkFootprintTags B400 2 tags400_2 = true := by decide +kernel
theorem labelsOK400_2 : checkTagLabels models2 tags400_2 = true := by decide +kernel

def tags400_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (3, [7, 0, 3]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 7, 4]), (1, [0, 5, 6]), (3, [0, 5, 7]), (3, [7, 0, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [3, 1, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (3, [3, 2, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (1, [3, 7, 4]), (1, [3, 5, 6]), (3, [3, 5, 7]), (3, [7, 3, 6]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK400_3 : checkFootprintTags B400 3 tags400_3 = true := by decide +kernel
theorem labelsOK400_3 : checkTagLabels models3 tags400_3 = true := by decide +kernel

def tags400_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (30, [0, 3, 1, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (11, [0, 1, 5, 7]), (30, [0, 6, 1, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (30, [0, 3, 2, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 6, 5]), (11, [0, 2, 5, 7]), (30, [0, 6, 2, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (3, [7, 0, 3, 4]), (3, [5, 0, 3, 6]), (30, [0, 3, 5, 7]), (11, [7, 0, 3, 6]), (3, [5, 0, 4, 6]), (13, [0, 5, 4, 7]), (3, [7, 0, 6, 4]), (13, [0, 7, 6, 5]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (11, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (11, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (13, [1, 3, 7, 4]), (13, [1, 3, 5, 6]), (11, [3, 1, 5, 7]), (30, [1, 7, 3, 6]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (13, [1, 6, 7, 4]), (3, [6, 1, 7, 5]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (13, [2, 3, 7, 4]), (13, [2, 3, 5, 6]), (11, [3, 2, 5, 7]), (30, [2, 7, 3, 6]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (3, [5, 3, 4, 6]), (13, [3, 5, 4, 7]), (3, [7, 3, 6, 4]), (13, [3, 7, 6, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK400_4 : checkFootprintTags B400 4 tags400_4 = true := by decide +kernel
theorem labelsOK400_4 : checkTagLabels models4 tags400_4 = true := by decide +kernel

def tags400_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3576, [0, 3, 4, 1, 2, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3294, [0, 3, 1, 2, 5, 7]), (7672, [0, 3, 6, 1, 2, 7]), (3576, [0, 4, 6, 1, 2, 5]), (1246, [0, 4, 1, 2, 5, 7]), (3576, [0, 6, 4, 1, 2, 7]), (1246, [0, 6, 1, 2, 7, 5]), (1246, [1, 5, 0, 3, 4, 6]), (3576, [0, 3, 4, 1, 5, 7]), (1246, [1, 7, 0, 3, 6, 4]), (3576, [0, 3, 6, 1, 7, 5]), (3448, [0, 4, 6, 1, 7, 5]), (1246, [2, 5, 0, 3, 4, 6]), (3576, [0, 3, 4, 2, 5, 7]), (1246, [2, 7, 0, 3, 6, 4]), (3576, [0, 3, 6, 2, 7, 5]), (3448, [0, 4, 6, 2, 7, 5]), (1182, [5, 7, 0, 3, 6, 4]), (3576, [1, 2, 5, 3, 4, 6]), (1246, [3, 4, 1, 2, 5, 7]), (3576, [1, 2, 7, 3, 6, 4]), (1246, [3, 6, 1, 2, 7, 5]), (1182, [4, 6, 1, 2, 7, 5]), (3448, [1, 5, 7, 3, 6, 4]), (3448, [2, 5, 7, 3, 6, 4])]
theorem tagsOK400_6 : checkFootprintTags B400 6 tags400_6 = true := by decide +kernel
theorem labelsOK400_6 : checkTagLabels models6 tags400_6 = true := by decide +kernel


theorem score400_0 : Erdos23Certificate89H8.block0 B400 = (-73284910273631992320000000000000) := by decide +kernel


theorem score400_1 : fastTagged1 B400 tags400_4 + 0 = (4505619124699545618755610001920) := by decide +kernel


theorem score400_2 : Erdos23Certificate89H8.independentPairScore B400 + (tg3 B400 tags400_6 + 0) = (0) := by decide +kernel


theorem score400_3 : fastTagged4 B400 tags400_4 + 0 = (516850693011771130740024084480) := by decide +kernel


theorem score400_4 : taggedBlock4 B400 tags400_6 = (86737478682890821533474900096000) := by decide +kernel


theorem score400_5 : Erdos23Certificate89H8.block5 B400 = (-6671399819391014400000000000000) := by decide +kernel


theorem score400_6 : taggedBlock6 B400 tags400_6 = (144896643058762166968520441856000) := by decide +kernel


theorem score400_7 : taggedBlock7 B400 tags400_6 = (0) := by decide +kernel


theorem score400_8 : fastTagged15 B400 tags400_4 + 0 = (-23557556983722212080722178437120) := by decide +kernel


theorem score400_9 : taggedBlock9 B400 tags400_6 = (0) := by decide +kernel


theorem score400_10 : fastTagged21 B400 tags400_4 + 0 = (21270257610111707657353992806400) := by decide +kernel


theorem score400_11 : taggedBlock11 B400 tags400_6 = (445620864233825280000000000000) := by decide +kernel


theorem score400_12 : taggedBlock12 B400 tags400_6 = (0) := by decide +kernel


theorem score400_13 : fastTagged29 B400 tags400_3 + 0 = (1219341108467272615986286540800) := by decide +kernel


theorem score400_14 : fastTagged30 B400 tags400_4 + 0 = (0) := by decide +kernel


theorem score400_15 : fastTagged31 B400 tags400_4 + 0 = (22019557908493113244583576586240) := by decide +kernel


theorem score400_16 : taggedBlock16 B400 tags400_6 = (580621916359457280000000000000) := by decide +kernel


theorem score400_17 : fastTagged37 B400 tags400_3 + 0 = (-7448921909321317245290308608000) := by decide +kernel


theorem score400_18 : taggedBlock18 B400 tags400_6 = (-111241427183544747651344487936000) := by decide +kernel


theorem score400_19 : fastTagged43 B400 tags400_4 + 0 = (-21685843496840826147564410127360) := by decide +kernel


theorem score400_20 : taggedBlock20 B400 tags400_6 = (-14215728181048289280000000000000) := by decide +kernel


theorem score400_21 : fastTagged48 B400 tags400_3 + 0 = (9516997590871870043315796902400) := by decide +kernel


theorem score400_22 : fastTagged49 B400 tags400_2 + 0 = (-13212967224876408190184505984000) := by decide +kernel


theorem score400_23 : taggedBlock23 B400 tags400_6 = (0) := by decide +kernel


theorem score400_24 : fastTagged51 B400 tags400_2 + 0 = (-6042835340337882689449347916800) := by decide +kernel


theorem score400_25 : Erdos23Certificate89H8.block25 B400 = (-20248514327775444480000000000000) := by decide +kernel


theorem score400_26 : taggedBlock26 B400 tags400_6 = (0) := by decide +kernel


theorem score400_27 : Erdos23Certificate89H8.compressedBlock27 B400 = (0) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked400 : score (Erdos23Enumeration.matrix 8 0x92365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B400 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B400 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B400 x y = Erdos23Certificate89H8Core.B400 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B400 symmetric Erdos23Certificate89H8Core.tags400_2  Erdos23Certificate89H8Core.tags400_3  Erdos23Certificate89H8Core.tags400_4  Erdos23Certificate89H8Core.tags400_6
    Erdos23Certificate89H8Core.tagsOK400_2 Erdos23Certificate89H8Core.labelsOK400_2 Erdos23Certificate89H8Core.tagsOK400_3 Erdos23Certificate89H8Core.labelsOK400_3 Erdos23Certificate89H8Core.tagsOK400_4 Erdos23Certificate89H8Core.labelsOK400_4 Erdos23Certificate89H8Core.tagsOK400_6 Erdos23Certificate89H8Core.labelsOK400_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score400_0, Erdos23Certificate89H8Core.score400_1, Erdos23Certificate89H8Core.score400_2, Erdos23Certificate89H8Core.score400_3, Erdos23Certificate89H8Core.score400_4, Erdos23Certificate89H8Core.score400_5, Erdos23Certificate89H8Core.score400_6, Erdos23Certificate89H8Core.score400_7, Erdos23Certificate89H8Core.score400_8, Erdos23Certificate89H8Core.score400_9, Erdos23Certificate89H8Core.score400_10, Erdos23Certificate89H8Core.score400_11, Erdos23Certificate89H8Core.score400_12, Erdos23Certificate89H8Core.score400_13, Erdos23Certificate89H8Core.score400_14, Erdos23Certificate89H8Core.score400_15, Erdos23Certificate89H8Core.score400_16, Erdos23Certificate89H8Core.score400_17, Erdos23Certificate89H8Core.score400_18, Erdos23Certificate89H8Core.score400_19, Erdos23Certificate89H8Core.score400_20, Erdos23Certificate89H8Core.score400_21, Erdos23Certificate89H8Core.score400_22, Erdos23Certificate89H8Core.score400_23, Erdos23Certificate89H8Core.score400_24, Erdos23Certificate89H8Core.score400_25, Erdos23Certificate89H8Core.score400_26, Erdos23Certificate89H8Core.score400_27]
  decide +kernel

end Erdos23Certificate89H8
