import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B348 : Matrix 8 := fromRows 8 #[70, 57, 57, 70, 6, 6, 137, 64]

def tags348_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (1, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (1, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK348_2 : checkFootprintTags B348 2 tags348_2 = true := by decide +kernel
theorem labelsOK348_2 : checkTagLabels models2 tags348_2 = true := by decide +kernel

def tags348_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [2, 0, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (3, [6, 0, 3]), (0, [0, 3, 7]), (0, [0, 4, 5]), (1, [0, 6, 4]), (0, [0, 4, 7]), (1, [0, 6, 5]), (0, [0, 5, 7]), (3, [6, 0, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (3, [5, 1, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 5, 6]), (1, [1, 5, 7]), (1, [6, 7, 1]), (3, [2, 3, 4]), (3, [2, 3, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 5, 6]), (1, [2, 5, 7]), (1, [6, 7, 2]), (0, [3, 4, 5]), (1, [3, 6, 4]), (0, [3, 4, 7]), (1, [3, 6, 5]), (0, [3, 5, 7]), (3, [6, 3, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK348_3 : checkFootprintTags B348 3 tags348_3 = true := by decide +kernel
theorem labelsOK348_3 : checkTagLabels models3 tags348_3 = true := by decide +kernel

def tags348_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (30, [0, 5, 1, 2]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (30, [0, 3, 1, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (13, [0, 1, 5, 6]), (3, [1, 0, 5, 7]), (13, [0, 6, 7, 1]), (11, [2, 0, 3, 4]), (11, [2, 0, 3, 5]), (30, [0, 3, 2, 6]), (3, [2, 0, 3, 7]), (11, [2, 0, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (13, [0, 2, 5, 6]), (3, [2, 0, 5, 7]), (13, [0, 6, 7, 2]), (0, [0, 3, 4, 5]), (3, [6, 0, 3, 4]), (0, [0, 3, 4, 7]), (3, [6, 0, 3, 5]), (0, [0, 3, 5, 7]), (11, [6, 0, 3, 7]), (1, [0, 6, 4, 5]), (0, [0, 4, 5, 7]), (3, [6, 0, 7, 4]), (3, [6, 0, 7, 5]), (30, [1, 2, 3, 4]), (30, [1, 2, 3, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (30, [1, 2, 4, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 2, 6]), (3, [5, 1, 2, 7]), (1, [6, 7, 1, 2]), (11, [1, 3, 4, 5]), (13, [1, 3, 6, 4]), (3, [1, 3, 4, 7]), (13, [1, 3, 6, 5]), (3, [1, 3, 5, 7]), (13, [3, 6, 7, 1]), (3, [1, 4, 5, 6]), (3, [1, 4, 5, 7]), (12, [1, 6, 7, 4]), (12, [1, 6, 7, 5]), (11, [2, 3, 4, 5]), (13, [2, 3, 6, 4]), (3, [2, 3, 4, 7]), (13, [2, 3, 6, 5]), (3, [2, 3, 5, 7]), (13, [3, 6, 7, 2]), (3, [2, 4, 5, 6]), (3, [2, 4, 5, 7]), (12, [2, 6, 7, 4]), (12, [2, 6, 7, 5]), (1, [3, 6, 4, 5]), (0, [3, 4, 5, 7]), (3, [6, 3, 7, 4]), (3, [6, 3, 7, 5]), (1, [6, 7, 4, 5])]
theorem tagsOK348_4 : checkFootprintTags B348 4 tags348_4 = true := by decide +kernel
theorem labelsOK348_4 : checkTagLabels models4 tags348_4 = true := by decide +kernel

def tags348_6 : List (RootTag 8) := [(3294, [1, 2, 0, 3, 4, 5]), (3576, [0, 3, 4, 1, 2, 6]), (222, [1, 2, 0, 3, 4, 7]), (3576, [0, 3, 5, 1, 2, 6]), (222, [1, 2, 0, 3, 5, 7]), (3302, [0, 3, 6, 7, 1, 2]), (3302, [1, 2, 0, 6, 4, 5]), (222, [1, 2, 0, 4, 5, 7]), (3298, [0, 4, 6, 7, 1, 2]), (3298, [0, 5, 6, 7, 1, 2]), (1118, [1, 6, 0, 3, 4, 5]), (75, [1, 0, 3, 4, 5, 7]), (1182, [1, 6, 0, 3, 7, 4]), (1182, [1, 6, 0, 3, 7, 5]), (1110, [1, 6, 0, 7, 4, 5]), (1118, [2, 6, 0, 3, 4, 5]), (75, [2, 0, 3, 4, 5, 7]), (1182, [2, 6, 0, 3, 7, 4]), (1182, [2, 6, 0, 3, 7, 5]), (1110, [2, 6, 0, 7, 4, 5]), (11, [6, 0, 3, 7, 4, 5]), (3302, [1, 2, 3, 6, 4, 5]), (222, [1, 2, 3, 4, 5, 7]), (3298, [3, 4, 6, 7, 1, 2]), (3298, [3, 5, 6, 7, 1, 2]), (3296, [1, 2, 6, 7, 4, 5]), (1110, [1, 6, 3, 7, 4, 5]), (1110, [2, 6, 3, 7, 4, 5])]
theorem tagsOK348_6 : checkFootprintTags B348 6 tags348_6 = true := by decide +kernel
theorem labelsOK348_6 : checkTagLabels models6 tags348_6 = true := by decide +kernel


theorem score348_0 : Erdos23Certificate89H8.block0 B348 = (-34668739754739256320000000000000) := by decide +kernel


theorem score348_1 : fastTagged1 B348 tags348_4 + 0 = (-8245113163482539108320862423040) := by decide +kernel


theorem score348_2 : Erdos23Certificate89H8.independentPairScore B348 + (tg3 B348 tags348_6 + 0) = (0) := by decide +kernel


theorem score348_3 : fastTagged4 B348 tags348_4 + 0 = (718573189136505467441786376960) := by decide +kernel


theorem score348_4 : taggedBlock4 B348 tags348_6 = (18822939848057773448765813376000) := by decide +kernel


theorem score348_5 : Erdos23Certificate89H8.block5 B348 = (-1187422297609363200000000000000) := by decide +kernel


theorem score348_6 : taggedBlock6 B348 tags348_6 = (9084951348640934692424970240000) := by decide +kernel


theorem score348_7 : taggedBlock7 B348 tags348_6 = (0) := by decide +kernel


theorem score348_8 : fastTagged15 B348 tags348_4 + 0 = (2067115398435633447338968903680) := by decide +kernel


theorem score348_9 : taggedBlock9 B348 tags348_6 = (0) := by decide +kernel


theorem score348_10 : fastTagged21 B348 tags348_4 + 0 = (2850779014469562997401618723840) := by decide +kernel


theorem score348_11 : taggedBlock11 B348 tags348_6 = (-11941789524663394675496448000000) := by decide +kernel


theorem score348_12 : taggedBlock12 B348 tags348_6 = (-28912294892102307840000000000000) := by decide +kernel


theorem score348_13 : fastTagged29 B348 tags348_3 + 0 = (8089942178915217141957272390400) := by decide +kernel


theorem score348_14 : fastTagged30 B348 tags348_4 + 0 = (6411360344597847952629634644480) := by decide +kernel


theorem score348_15 : fastTagged31 B348 tags348_4 + 0 = (20944183057929111118456794094080) := by decide +kernel


theorem score348_16 : taggedBlock16 B348 tags348_6 = (7467847330822623360000000000000) := by decide +kernel


theorem score348_17 : fastTagged37 B348 tags348_3 + 0 = (7765435740158711914408818508800) := by decide +kernel


theorem score348_18 : taggedBlock18 B348 tags348_6 = (34408657293013745280000000000000) := by decide +kernel


theorem score348_19 : fastTagged43 B348 tags348_4 + 0 = (16852640279205321327440559905280) := by decide +kernel


theorem score348_20 : taggedBlock20 B348 tags348_6 = (-11526389830486460160000000000000) := by decide +kernel


theorem score348_21 : fastTagged48 B348 tags348_3 + 0 = (-13771659526582895657601209328000) := by decide +kernel


theorem score348_22 : fastTagged49 B348 tags348_2 + 0 = (2911543863155220701871340416000) := by decide +kernel


theorem score348_23 : taggedBlock23 B348 tags348_6 = (-874806817774095360000000000000) := by decide +kernel


theorem score348_24 : fastTagged51 B348 tags348_2 + 0 = (1755492905183475594012085440000) := by decide +kernel


theorem score348_25 : Erdos23Certificate89H8.block25 B348 = (-29261278481458028544000000000000) := by decide +kernel


theorem score348_26 : taggedBlock26 B348 tags348_6 = (0) := by decide +kernel


theorem score348_27 : Erdos23Certificate89H8.compressedBlock27 B348 = (134648875467912960000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked348 : score (Erdos23Enumeration.matrix 8 0x80499b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B348 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B348 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B348 x y = Erdos23Certificate89H8Core.B348 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B348 symmetric Erdos23Certificate89H8Core.tags348_2  Erdos23Certificate89H8Core.tags348_3  Erdos23Certificate89H8Core.tags348_4  Erdos23Certificate89H8Core.tags348_6
    Erdos23Certificate89H8Core.tagsOK348_2 Erdos23Certificate89H8Core.labelsOK348_2 Erdos23Certificate89H8Core.tagsOK348_3 Erdos23Certificate89H8Core.labelsOK348_3 Erdos23Certificate89H8Core.tagsOK348_4 Erdos23Certificate89H8Core.labelsOK348_4 Erdos23Certificate89H8Core.tagsOK348_6 Erdos23Certificate89H8Core.labelsOK348_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score348_0, Erdos23Certificate89H8Core.score348_1, Erdos23Certificate89H8Core.score348_2, Erdos23Certificate89H8Core.score348_3, Erdos23Certificate89H8Core.score348_4, Erdos23Certificate89H8Core.score348_5, Erdos23Certificate89H8Core.score348_6, Erdos23Certificate89H8Core.score348_7, Erdos23Certificate89H8Core.score348_8, Erdos23Certificate89H8Core.score348_9, Erdos23Certificate89H8Core.score348_10, Erdos23Certificate89H8Core.score348_11, Erdos23Certificate89H8Core.score348_12, Erdos23Certificate89H8Core.score348_13, Erdos23Certificate89H8Core.score348_14, Erdos23Certificate89H8Core.score348_15, Erdos23Certificate89H8Core.score348_16, Erdos23Certificate89H8Core.score348_17, Erdos23Certificate89H8Core.score348_18, Erdos23Certificate89H8Core.score348_19, Erdos23Certificate89H8Core.score348_20, Erdos23Certificate89H8Core.score348_21, Erdos23Certificate89H8Core.score348_22, Erdos23Certificate89H8Core.score348_23, Erdos23Certificate89H8Core.score348_24, Erdos23Certificate89H8Core.score348_25, Erdos23Certificate89H8Core.score348_26, Erdos23Certificate89H8Core.score348_27]
  decide +kernel

end Erdos23Certificate89H8
