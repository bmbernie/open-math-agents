import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B396 : Matrix 8 := fromRows 8 #[38, 89, 89, 38, 38, 153, 6, 32]

def tags396_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK396_2 : checkFootprintTags B396 2 tags396_2 = true := by decide +kernel
theorem labelsOK396_2 : checkTagLabels models2 tags396_2 = true := by decide +kernel

def tags396_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (0, [0, 3, 7]), (3, [5, 0, 4]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [0, 5, 6]), (3, [5, 0, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK396_3 : checkFootprintTags B396 3 tags396_3 = true := by decide +kernel
theorem labelsOK396_3 : checkTagLabels models3 tags396_3 = true := by decide +kernel

def tags396_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 6, 5]), (13, [0, 5, 7, 1]), (3, [1, 0, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 6, 5]), (13, [0, 5, 7, 2]), (3, [2, 0, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (3, [5, 0, 3, 6]), (11, [5, 0, 3, 7]), (0, [0, 3, 6, 7]), (3, [5, 0, 4, 6]), (11, [5, 0, 4, 7]), (0, [0, 4, 6, 7]), (3, [5, 0, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (1, [5, 7, 1, 2]), (3, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [3, 5, 7, 1]), (3, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (13, [4, 5, 7, 1]), (3, [1, 4, 6, 7]), (12, [1, 5, 7, 6]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (13, [3, 5, 7, 2]), (3, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (3, [5, 3, 7, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK396_4 : checkFootprintTags B396 4 tags396_4 = true := by decide +kernel
theorem labelsOK396_4 : checkTagLabels models4 tags396_4 = true := by decide +kernel

def tags396_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 6, 1, 2, 5]), (3302, [0, 3, 5, 7, 1, 2]), (222, [1, 2, 0, 3, 6, 7]), (3576, [0, 4, 6, 1, 2, 5]), (3302, [0, 4, 5, 7, 1, 2]), (222, [1, 2, 0, 4, 6, 7]), (3298, [0, 6, 5, 7, 1, 2]), (1246, [1, 5, 0, 3, 4, 6]), (1246, [5, 1, 0, 3, 4, 7]), (75, [1, 0, 3, 4, 6, 7]), (1182, [1, 5, 0, 3, 7, 6]), (1182, [1, 5, 0, 4, 7, 6]), (1246, [2, 5, 0, 3, 4, 6]), (1246, [5, 2, 0, 3, 4, 7]), (75, [2, 0, 3, 4, 6, 7]), (1182, [2, 5, 0, 3, 7, 6]), (1182, [2, 5, 0, 4, 7, 6]), (75, [5, 0, 3, 4, 7, 6]), (3576, [1, 2, 5, 3, 4, 6]), (3302, [3, 4, 5, 7, 1, 2]), (222, [1, 2, 3, 4, 6, 7]), (3298, [3, 6, 5, 7, 1, 2]), (3298, [4, 6, 5, 7, 1, 2]), (1182, [1, 5, 3, 4, 7, 6]), (1182, [2, 5, 3, 4, 7, 6])]
theorem tagsOK396_6 : checkFootprintTags B396 6 tags396_6 = true := by decide +kernel
theorem labelsOK396_6 : checkTagLabels models6 tags396_6 = true := by decide +kernel


theorem score396_0 : Erdos23Certificate89H8.block0 B396 = (-47540796594370168320000000000000) := by decide +kernel


theorem score396_1 : fastTagged1 B396 tags396_4 + 0 = (3644027898623956249778673100800) := by decide +kernel


theorem score396_2 : Erdos23Certificate89H8.independentPairScore B396 + (tg3 B396 tags396_6 + 0) = (0) := by decide +kernel


theorem score396_3 : fastTagged4 B396 tags396_4 + 0 = (626260031571771497527558525440) := by decide +kernel


theorem score396_4 : taggedBlock4 B396 tags396_6 = (-14179829159645604198253518624000) := by decide +kernel


theorem score396_5 : Erdos23Certificate89H8.block5 B396 = (762814640619440640000000000000) := by decide +kernel


theorem score396_6 : taggedBlock6 B396 tags396_6 = (56855045395993725777845329920000) := by decide +kernel


theorem score396_7 : taggedBlock7 B396 tags396_6 = (0) := by decide +kernel


theorem score396_8 : fastTagged15 B396 tags396_4 + 0 = (-8817619992777140826191229728640) := by decide +kernel


theorem score396_9 : taggedBlock9 B396 tags396_6 = (0) := by decide +kernel


theorem score396_10 : fastTagged21 B396 tags396_4 + 0 = (1380694789352986375246703746560) := by decide +kernel


theorem score396_11 : taggedBlock11 B396 tags396_6 = (5498842516826508593765328384000) := by decide +kernel


theorem score396_12 : taggedBlock12 B396 tags396_6 = (-27261202676551018560000000000000) := by decide +kernel


theorem score396_13 : fastTagged29 B396 tags396_3 + 0 = (-622788639770979204002639913600) := by decide +kernel


theorem score396_14 : fastTagged30 B396 tags396_4 + 0 = (-1148169250712107683092649369600) := by decide +kernel


theorem score396_15 : fastTagged31 B396 tags396_4 + 0 = (-29607267715743401171179851962880) := by decide +kernel


theorem score396_16 : taggedBlock16 B396 tags396_6 = (-2624244364993426560000000000000) := by decide +kernel


theorem score396_17 : fastTagged37 B396 tags396_3 + 0 = (761443800243005568133135152000) := by decide +kernel


theorem score396_18 : taggedBlock18 B396 tags396_6 = (12349020124475966423850462720000) := by decide +kernel


theorem score396_19 : fastTagged43 B396 tags396_4 + 0 = (44858903348070316411669574380800) := by decide +kernel


theorem score396_20 : taggedBlock20 B396 tags396_6 = (-11841998811912339840000000000000) := by decide +kernel


theorem score396_21 : fastTagged48 B396 tags396_3 + 0 = (-17674114029252078210174408816000) := by decide +kernel


theorem score396_22 : fastTagged49 B396 tags396_2 + 0 = (2563524030870528035461284672000) := by decide +kernel


theorem score396_23 : taggedBlock23 B396 tags396_6 = (0) := by decide +kernel


theorem score396_24 : fastTagged51 B396 tags396_2 + 0 = (1033258383821337767877354278400) := by decide +kernel


theorem score396_25 : Erdos23Certificate89H8.block25 B396 = (-41130007501691243520000000000000) := by decide +kernel


theorem score396_26 : taggedBlock26 B396 tags396_6 = (0) := by decide +kernel


theorem score396_27 : Erdos23Certificate89H8.compressedBlock27 B396 = (713421864374345280000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked396 : score (Erdos23Enumeration.matrix 8 0x40365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B396 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B396 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B396 x y = Erdos23Certificate89H8Core.B396 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B396 symmetric Erdos23Certificate89H8Core.tags396_2  Erdos23Certificate89H8Core.tags396_3  Erdos23Certificate89H8Core.tags396_4  Erdos23Certificate89H8Core.tags396_6
    Erdos23Certificate89H8Core.tagsOK396_2 Erdos23Certificate89H8Core.labelsOK396_2 Erdos23Certificate89H8Core.tagsOK396_3 Erdos23Certificate89H8Core.labelsOK396_3 Erdos23Certificate89H8Core.tagsOK396_4 Erdos23Certificate89H8Core.labelsOK396_4 Erdos23Certificate89H8Core.tagsOK396_6 Erdos23Certificate89H8Core.labelsOK396_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score396_0, Erdos23Certificate89H8Core.score396_1, Erdos23Certificate89H8Core.score396_2, Erdos23Certificate89H8Core.score396_3, Erdos23Certificate89H8Core.score396_4, Erdos23Certificate89H8Core.score396_5, Erdos23Certificate89H8Core.score396_6, Erdos23Certificate89H8Core.score396_7, Erdos23Certificate89H8Core.score396_8, Erdos23Certificate89H8Core.score396_9, Erdos23Certificate89H8Core.score396_10, Erdos23Certificate89H8Core.score396_11, Erdos23Certificate89H8Core.score396_12, Erdos23Certificate89H8Core.score396_13, Erdos23Certificate89H8Core.score396_14, Erdos23Certificate89H8Core.score396_15, Erdos23Certificate89H8Core.score396_16, Erdos23Certificate89H8Core.score396_17, Erdos23Certificate89H8Core.score396_18, Erdos23Certificate89H8Core.score396_19, Erdos23Certificate89H8Core.score396_20, Erdos23Certificate89H8Core.score396_21, Erdos23Certificate89H8Core.score396_22, Erdos23Certificate89H8Core.score396_23, Erdos23Certificate89H8Core.score396_24, Erdos23Certificate89H8Core.score396_25, Erdos23Certificate89H8Core.score396_26, Erdos23Certificate89H8Core.score396_27]
  decide +kernel

end Erdos23Certificate89H8
