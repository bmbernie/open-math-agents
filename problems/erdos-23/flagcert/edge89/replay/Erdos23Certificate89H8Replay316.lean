import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B316 : Matrix 8 := fromRows 8 #[6, 121, 25, 6, 6, 2, 2, 0]

def tags316_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK316_2 : checkFootprintTags B316 2 tags316_2 = true := by decide +kernel
theorem labelsOK316_2 : checkTagLabels models2 tags316_2 = true := by decide +kernel

def tags316_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (1, [1, 6, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (3, [1, 5, 6]), (1, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK316_3 : checkFootprintTags B316 3 tags316_3 = true := by decide +kernel
theorem labelsOK316_3 : checkTagLabels models3 tags316_3 = true := by decide +kernel

def tags316_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (13, [0, 1, 6, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (11, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (0, [0, 3, 5, 6]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (13, [1, 3, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (13, [1, 4, 2, 6]), (3, [4, 1, 2, 7]), (3, [1, 5, 6, 2]), (1, [1, 5, 2, 7]), (1, [1, 6, 2, 7]), (11, [1, 3, 4, 5]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (11, [1, 3, 5, 6]), (3, [1, 3, 5, 7]), (3, [1, 3, 6, 7]), (11, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (3, [1, 4, 6, 7]), (3, [1, 5, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (1, [2, 3, 5, 6]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK316_4 : checkFootprintTags B316 4 tags316_4 = true := by decide +kernel
theorem labelsOK316_4 : checkTagLabels models4 tags316_4 = true := by decide +kernel

def tags316_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (1246, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (1118, [1, 2, 0, 3, 5, 6]), (94, [1, 2, 0, 3, 5, 7]), (94, [1, 2, 0, 3, 6, 7]), (1118, [1, 2, 0, 4, 5, 6]), (94, [1, 2, 0, 4, 5, 7]), (94, [1, 2, 0, 4, 6, 7]), (77, [1, 0, 2, 5, 6, 7]), (1099, [1, 0, 3, 4, 5, 6]), (75, [1, 0, 3, 4, 5, 7]), (75, [1, 0, 3, 4, 6, 7]), (75, [1, 0, 3, 5, 6, 7]), (75, [1, 0, 4, 5, 6, 7]), (11, [2, 0, 3, 4, 5, 6]), (11, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (3, [2, 0, 3, 5, 6, 7]), (3, [2, 0, 4, 5, 6, 7]), (0, [0, 3, 4, 5, 6, 7]), (1118, [1, 2, 3, 4, 5, 6]), (94, [1, 2, 3, 4, 5, 7]), (94, [1, 2, 3, 4, 6, 7]), (77, [1, 3, 2, 5, 6, 7]), (77, [1, 4, 2, 5, 6, 7]), (75, [1, 3, 4, 5, 6, 7]), (3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK316_6 : checkFootprintTags B316 6 tags316_6 = true := by decide +kernel
theorem labelsOK316_6 : checkTagLabels models6 tags316_6 = true := by decide +kernel


theorem score316_0 : Erdos23Certificate89H8.block0 B316 = (3947430764153479680000000000000) := by decide +kernel


theorem score316_1 : fastTagged1 B316 tags316_4 + 0 = (0) := by decide +kernel


theorem score316_2 : Erdos23Certificate89H8.independentPairScore B316 + (tg3 B316 tags316_6 + 0) = (-57134088750636817920000000000000) := by decide +kernel


theorem score316_3 : fastTagged4 B316 tags316_4 + 0 = (-567446260083254234012653424640) := by decide +kernel


theorem score316_4 : taggedBlock4 B316 tags316_6 = (0) := by decide +kernel


theorem score316_5 : Erdos23Certificate89H8.block5 B316 = (-926870267006893440000000000000) := by decide +kernel


theorem score316_6 : taggedBlock6 B316 tags316_6 = (24206037462846283486449002688000) := by decide +kernel


theorem score316_7 : taggedBlock7 B316 tags316_6 = (0) := by decide +kernel


theorem score316_8 : fastTagged15 B316 tags316_4 + 0 = (26252432960309722480196564922240) := by decide +kernel


theorem score316_9 : taggedBlock9 B316 tags316_6 = (0) := by decide +kernel


theorem score316_10 : fastTagged21 B316 tags316_4 + 0 = (11004063768355803775805511705600) := by decide +kernel


theorem score316_11 : taggedBlock11 B316 tags316_6 = (2406628538577869760000000000000) := by decide +kernel


theorem score316_12 : taggedBlock12 B316 tags316_6 = (0) := by decide +kernel


theorem score316_13 : fastTagged29 B316 tags316_3 + 0 = (5897945658545168380535929392000) := by decide +kernel


theorem score316_14 : fastTagged30 B316 tags316_4 + 0 = (-7842217127805172464496945194240) := by decide +kernel


theorem score316_15 : fastTagged31 B316 tags316_4 + 0 = (-10791142323876540069273934917120) := by decide +kernel


theorem score316_16 : taggedBlock16 B316 tags316_6 = (0) := by decide +kernel


theorem score316_17 : fastTagged37 B316 tags316_3 + 0 = (60641218480754200709793484742400) := by decide +kernel


theorem score316_18 : taggedBlock18 B316 tags316_6 = (-15675250968827825760000000000000) := by decide +kernel


theorem score316_19 : fastTagged43 B316 tags316_4 + 0 = (-354938298474756089066789249280) := by decide +kernel


theorem score316_20 : taggedBlock20 B316 tags316_6 = (-47475174343815187200000000000000) := by decide +kernel


theorem score316_21 : fastTagged48 B316 tags316_3 + 0 = (-2161585078969440600504011491200) := by decide +kernel


theorem score316_22 : fastTagged49 B316 tags316_2 + 0 = (11476535943767401561664909376000) := by decide +kernel


theorem score316_23 : taggedBlock23 B316 tags316_6 = (-5467542611088096000000000000000) := by decide +kernel


theorem score316_24 : fastTagged51 B316 tags316_2 + 0 = (-2747602749210868852093321977600) := by decide +kernel


theorem score316_25 : Erdos23Certificate89H8.block25 B316 = (23578579410947447040000000000000) := by decide +kernel


theorem score316_26 : taggedBlock26 B316 tags316_6 = (3495441372025901760000000000000) := by decide +kernel


theorem score316_27 : Erdos23Certificate89H8.compressedBlock27 B316 = (-21860172540347137920000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked316 : score (Erdos23Enumeration.matrix 8 0x109b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B316 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B316 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B316 x y = Erdos23Certificate89H8Core.B316 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B316 symmetric Erdos23Certificate89H8Core.tags316_2  Erdos23Certificate89H8Core.tags316_3  Erdos23Certificate89H8Core.tags316_4  Erdos23Certificate89H8Core.tags316_6
    Erdos23Certificate89H8Core.tagsOK316_2 Erdos23Certificate89H8Core.labelsOK316_2 Erdos23Certificate89H8Core.tagsOK316_3 Erdos23Certificate89H8Core.labelsOK316_3 Erdos23Certificate89H8Core.tagsOK316_4 Erdos23Certificate89H8Core.labelsOK316_4 Erdos23Certificate89H8Core.tagsOK316_6 Erdos23Certificate89H8Core.labelsOK316_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score316_0, Erdos23Certificate89H8Core.score316_1, Erdos23Certificate89H8Core.score316_2, Erdos23Certificate89H8Core.score316_3, Erdos23Certificate89H8Core.score316_4, Erdos23Certificate89H8Core.score316_5, Erdos23Certificate89H8Core.score316_6, Erdos23Certificate89H8Core.score316_7, Erdos23Certificate89H8Core.score316_8, Erdos23Certificate89H8Core.score316_9, Erdos23Certificate89H8Core.score316_10, Erdos23Certificate89H8Core.score316_11, Erdos23Certificate89H8Core.score316_12, Erdos23Certificate89H8Core.score316_13, Erdos23Certificate89H8Core.score316_14, Erdos23Certificate89H8Core.score316_15, Erdos23Certificate89H8Core.score316_16, Erdos23Certificate89H8Core.score316_17, Erdos23Certificate89H8Core.score316_18, Erdos23Certificate89H8Core.score316_19, Erdos23Certificate89H8Core.score316_20, Erdos23Certificate89H8Core.score316_21, Erdos23Certificate89H8Core.score316_22, Erdos23Certificate89H8Core.score316_23, Erdos23Certificate89H8Core.score316_24, Erdos23Certificate89H8Core.score316_25, Erdos23Certificate89H8Core.score316_26, Erdos23Certificate89H8Core.score316_27]
  decide +kernel

end Erdos23Certificate89H8
