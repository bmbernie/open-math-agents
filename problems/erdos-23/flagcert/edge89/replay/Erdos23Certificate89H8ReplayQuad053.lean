import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B53 : Matrix 8 := fromRows 8 #[14, 49, 1, 1, 2, 2, 0, 0]

def tags53_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (1, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (0, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (0, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK53_2 : checkFootprintTags B53 2 tags53_2 = true := by decide +kernel
theorem labelsOK53_2 : checkTagLabels models2 tags53_2 = true := by decide +kernel

def tags53_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [0, 1, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [0, 2, 3]), (1, [0, 2, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 5]), (1, [0, 3, 6]), (1, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (0, [1, 2, 3]), (1, [1, 4, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (1, [1, 4, 3]), (1, [1, 5, 3]), (0, [1, 3, 6]), (0, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (0, [2, 3, 4]), (0, [2, 3, 5]), (0, [2, 3, 6]), (0, [2, 3, 7]), (0, [2, 4, 5]), (0, [2, 4, 6]), (0, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (0, [3, 5, 6]), (0, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK53_3 : checkFootprintTags B53 3 tags53_3 = true := by decide +kernel
theorem labelsOK53_3 : checkTagLabels models3 tags53_3 = true := by decide +kernel

def tags53_4 : List (RootTag 8) := [(11, [0, 1, 2, 3]), (13, [0, 1, 4, 2]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (13, [0, 1, 4, 3]), (13, [0, 1, 5, 3]), (3, [0, 1, 3, 6]), (3, [0, 1, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (3, [1, 0, 5, 6]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (3, [0, 2, 3, 4]), (3, [0, 2, 3, 5]), (3, [0, 2, 3, 6]), (3, [0, 2, 3, 7]), (1, [0, 2, 4, 5]), (1, [0, 2, 4, 6]), (1, [0, 2, 4, 7]), (1, [0, 2, 5, 6]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (1, [0, 3, 4, 5]), (1, [0, 3, 4, 6]), (1, [0, 3, 4, 7]), (1, [0, 3, 5, 6]), (1, [0, 3, 5, 7]), (1, [0, 3, 6, 7]), (0, [0, 4, 5, 6]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (1, [1, 4, 2, 3]), (1, [1, 5, 2, 3]), (0, [1, 2, 3, 6]), (0, [1, 2, 3, 7]), (3, [1, 4, 5, 2]), (1, [1, 4, 2, 6]), (1, [1, 4, 2, 7]), (1, [1, 5, 2, 6]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (3, [1, 4, 5, 3]), (1, [1, 4, 3, 6]), (1, [1, 4, 3, 7]), (1, [1, 5, 3, 6]), (1, [1, 5, 3, 7]), (0, [1, 3, 6, 7]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (1, [1, 5, 6, 7]), (0, [2, 3, 4, 5]), (0, [2, 3, 4, 6]), (0, [2, 3, 4, 7]), (0, [2, 3, 5, 6]), (0, [2, 3, 5, 7]), (0, [2, 3, 6, 7]), (0, [2, 4, 5, 6]), (0, [2, 4, 5, 7]), (0, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (0, [3, 4, 5, 6]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (0, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK53_4 : checkFootprintTags B53 4 tags53_4 = true := by decide +kernel
theorem labelsOK53_4 : checkTagLabels models4 tags53_4 = true := by decide +kernel

def tags53_6 : List (RootTag 8) := [(1109, [0, 1, 4, 5, 2, 3]), (77, [0, 1, 4, 2, 3, 6]), (77, [0, 1, 4, 2, 3, 7]), (77, [0, 1, 5, 2, 3, 6]), (77, [0, 1, 5, 2, 3, 7]), (11, [0, 1, 2, 3, 6, 7]), (77, [1, 0, 2, 4, 5, 6]), (77, [1, 0, 2, 4, 5, 7]), (13, [0, 1, 4, 2, 6, 7]), (13, [0, 1, 5, 2, 6, 7]), (77, [1, 0, 3, 4, 5, 6]), (77, [1, 0, 3, 4, 5, 7]), (13, [0, 1, 4, 3, 6, 7]), (13, [0, 1, 5, 3, 6, 7]), (11, [1, 0, 4, 5, 6, 7]), (3, [0, 2, 3, 4, 5, 6]), (3, [0, 2, 3, 4, 5, 7]), (3, [0, 2, 3, 4, 6, 7]), (3, [0, 2, 3, 5, 6, 7]), (1, [0, 2, 4, 5, 6, 7]), (1, [0, 3, 4, 5, 6, 7]), (3, [1, 4, 5, 2, 3, 6]), (3, [1, 4, 5, 2, 3, 7]), (1, [1, 4, 2, 3, 6, 7]), (1, [1, 5, 2, 3, 6, 7]), (3, [1, 4, 5, 2, 6, 7]), (3, [1, 4, 5, 3, 6, 7]), (0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK53_6 : checkFootprintTags B53 6 tags53_6 = true := by decide +kernel
theorem labelsOK53_6 : checkTagLabels models6 tags53_6 = true := by decide +kernel


theorem score53_0 : Erdos23Certificate89H8.block0 B53 = (42563601283046215680000000000000) := by decide +kernel


theorem score53_1 : fastTagged1 B53 tags53_4 + 0 = (0) := by decide +kernel


theorem score53_2 : Erdos23Certificate89H8.independentPairScore B53 + (tg3 B53 tags53_6 + 0) = (318632418032397638400000000000000) := by decide +kernel


theorem score53_3 : fastTagged4 B53 tags53_4 + 0 = (4026429223742653141268922439680) := by decide +kernel


theorem score53_4 : taggedBlock4 B53 tags53_6 = (0) := by decide +kernel


theorem score53_5 : Erdos23Certificate89H8.block5 B53 = (-741684041156298240000000000000) := by decide +kernel


theorem score53_6 : taggedBlock6 B53 tags53_6 = (-62418264715272533760000000000000) := by decide +kernel


theorem score53_7 : taggedBlock7 B53 tags53_6 = (0) := by decide +kernel


theorem score53_8 : fastTagged15 B53 tags53_4 + 0 = (0) := by decide +kernel


theorem score53_9 : taggedBlock9 B53 tags53_6 = (-31616483358397956480000000000000) := by decide +kernel


theorem score53_10 : fastTagged21 B53 tags53_4 + 0 = (-28645066459580825293074775111680) := by decide +kernel


theorem score53_11 : taggedBlock11 B53 tags53_6 = (-90337773609264867840000000000000) := by decide +kernel


theorem score53_12 : taggedBlock12 B53 tags53_6 = (0) := by decide +kernel


theorem score53_13 : fastTagged29 B53 tags53_3 + 0 = (-4519949286229485817811930150400) := by decide +kernel


theorem score53_14 : fastTagged30 B53 tags53_4 + 0 = (9798494649865010744476879411200) := by decide +kernel


theorem score53_15 : fastTagged31 B53 tags53_4 + 0 = (10302349929851303791725054128640) := by decide +kernel


theorem score53_16 : taggedBlock16 B53 tags53_6 = (0) := by decide +kernel


theorem score53_17 : fastTagged37 B53 tags53_3 + 0 = (-10737387105291391926530025676800) := by decide +kernel


theorem score53_18 : taggedBlock18 B53 tags53_6 = (0) := by decide +kernel


theorem score53_19 : fastTagged43 B53 tags53_4 + 0 = (-91076519707909543299849093918720) := by decide +kernel


theorem score53_20 : taggedBlock20 B53 tags53_6 = (-50054868361607155200000000000000) := by decide +kernel


theorem score53_21 : fastTagged48 B53 tags53_3 + 0 = (-8007001905515565784634729203200) := by decide +kernel


theorem score53_22 : quadFast49 B53 tags53_2 + 0 = (-4586121839461287149044618752000) := by decide +kernel


theorem score53_23 : taggedBlock23 B53 tags53_6 = (0) := by decide +kernel


theorem score53_24 : fastTagged51 B53 tags53_2 + 0 = (4008726730468826764576685337600) := by decide +kernel


theorem score53_25 : Erdos23Certificate89H8.block25 B53 = (-81407590968743424000000000000) := by decide +kernel


theorem score53_26 : taggedBlock26 B53 tags53_6 = (0) := by decide +kernel


theorem score53_27 : Erdos23Certificate89H8.compressedBlock27 B53 = (-6638334344305171200000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked53 : score (Erdos23Enumeration.matrix 8 0x88b) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B53 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B53 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B53 x y = Erdos23Certificate89H8Core.B53 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B53 symmetric Erdos23Certificate89H8Core.tags53_2  Erdos23Certificate89H8Core.tags53_3  Erdos23Certificate89H8Core.tags53_4  Erdos23Certificate89H8Core.tags53_6
    Erdos23Certificate89H8Core.tagsOK53_2 Erdos23Certificate89H8Core.labelsOK53_2 Erdos23Certificate89H8Core.tagsOK53_3 Erdos23Certificate89H8Core.labelsOK53_3 Erdos23Certificate89H8Core.tagsOK53_4 Erdos23Certificate89H8Core.labelsOK53_4 Erdos23Certificate89H8Core.tagsOK53_6 Erdos23Certificate89H8Core.labelsOK53_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score53_0, Erdos23Certificate89H8Core.score53_1, Erdos23Certificate89H8Core.score53_2, Erdos23Certificate89H8Core.score53_3, Erdos23Certificate89H8Core.score53_4, Erdos23Certificate89H8Core.score53_5, Erdos23Certificate89H8Core.score53_6, Erdos23Certificate89H8Core.score53_7, Erdos23Certificate89H8Core.score53_8, Erdos23Certificate89H8Core.score53_9, Erdos23Certificate89H8Core.score53_10, Erdos23Certificate89H8Core.score53_11, Erdos23Certificate89H8Core.score53_12, Erdos23Certificate89H8Core.score53_13, Erdos23Certificate89H8Core.score53_14, Erdos23Certificate89H8Core.score53_15, Erdos23Certificate89H8Core.score53_16, Erdos23Certificate89H8Core.score53_17, Erdos23Certificate89H8Core.score53_18, Erdos23Certificate89H8Core.score53_19, Erdos23Certificate89H8Core.score53_20, Erdos23Certificate89H8Core.score53_21, Erdos23Certificate89H8Core.score53_22, Erdos23Certificate89H8Core.score53_23, Erdos23Certificate89H8Core.score53_24, Erdos23Certificate89H8Core.score53_25, Erdos23Certificate89H8Core.score53_26, Erdos23Certificate89H8Core.score53_27]
  decide +kernel

end Erdos23Certificate89H8

