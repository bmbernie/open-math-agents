import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B392 : Matrix 8 := fromRows 8 #[166, 89, 89, 38, 38, 25, 6, 1]

def tags392_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK392_2 : checkFootprintTags B392 2 tags392_2 = true := by decide +kernel
theorem labelsOK392_2 : checkTagLabels models2 tags392_2 = true := by decide +kernel

def tags392_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (0, [0, 3, 6]), (1, [0, 7, 3]), (3, [5, 0, 4]), (0, [0, 4, 6]), (1, [0, 7, 4]), (1, [0, 5, 6]), (3, [0, 5, 7]), (1, [0, 7, 6]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [1, 4, 6]), (1, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (1, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [2, 3, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK392_3 : checkFootprintTags B392 3 tags392_3 = true := by decide +kernel
theorem labelsOK392_3 : checkTagLabels models3 tags392_3 = true := by decide +kernel

def tags392_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (30, [0, 4, 1, 5]), (11, [1, 0, 4, 6]), (13, [0, 1, 4, 7]), (13, [0, 1, 6, 5]), (11, [0, 1, 5, 7]), (13, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (11, [2, 0, 3, 6]), (13, [0, 2, 3, 7]), (30, [0, 4, 2, 5]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (13, [0, 2, 6, 5]), (11, [0, 2, 5, 7]), (13, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (3, [5, 0, 3, 6]), (13, [0, 5, 3, 7]), (1, [0, 7, 3, 6]), (3, [5, 0, 4, 6]), (13, [0, 5, 4, 7]), (1, [0, 7, 4, 6]), (3, [0, 5, 7, 6]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (30, [1, 2, 3, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (30, [1, 2, 4, 6]), (3, [4, 1, 2, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (3, [6, 1, 2, 7]), (30, [1, 5, 3, 4]), (11, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (3, [1, 3, 6, 7]), (13, [1, 4, 5, 6]), (3, [4, 1, 5, 7]), (3, [1, 4, 6, 7]), (1, [1, 6, 5, 7]), (30, [2, 5, 3, 4]), (11, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (13, [2, 3, 5, 6]), (3, [3, 2, 5, 7]), (3, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (3, [2, 4, 6, 7]), (1, [2, 6, 5, 7]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK392_4 : checkFootprintTags B392 4 tags392_4 = true := by decide +kernel
theorem labelsOK392_4 : checkTagLabels models4 tags392_4 = true := by decide +kernel

def tags392_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (3294, [1, 2, 0, 3, 4, 6]), (3302, [1, 2, 0, 7, 3, 4]), (3576, [0, 3, 6, 1, 2, 5]), (1246, [0, 3, 1, 2, 5, 7]), (3302, [1, 2, 0, 7, 3, 6]), (3576, [0, 4, 6, 1, 2, 5]), (1246, [0, 4, 1, 2, 5, 7]), (3302, [1, 2, 0, 7, 4, 6]), (1118, [0, 6, 1, 2, 5, 7]), (1246, [1, 5, 0, 3, 4, 6]), (3302, [1, 5, 0, 7, 3, 4]), (1101, [1, 0, 7, 3, 4, 6]), (1197, [0, 1, 3, 5, 6, 7]), (1197, [0, 1, 4, 5, 6, 7]), (1246, [2, 5, 0, 3, 4, 6]), (3302, [2, 5, 0, 7, 3, 4]), (1101, [2, 0, 7, 3, 4, 6]), (1197, [0, 2, 3, 5, 6, 7]), (1197, [0, 2, 4, 5, 6, 7]), (77, [5, 0, 7, 3, 4, 6]), (3576, [1, 2, 5, 3, 4, 6]), (222, [3, 4, 1, 2, 5, 7]), (222, [1, 2, 3, 4, 6, 7]), (94, [3, 6, 1, 2, 5, 7]), (94, [4, 6, 1, 2, 5, 7]), (94, [1, 5, 3, 4, 6, 7]), (94, [2, 5, 3, 4, 6, 7])]
theorem tagsOK392_6 : checkFootprintTags B392 6 tags392_6 = true := by decide +kernel
theorem labelsOK392_6 : checkTagLabels models6 tags392_6 = true := by decide +kernel


theorem score392_0 : Erdos23Certificate89H8.block0 B392 = (-47540796594370168320000000000000) := by decide +kernel


theorem score392_1 : fastTagged1 B392 tags392_4 + 0 = (0) := by decide +kernel


theorem score392_2 : Erdos23Certificate89H8.independentPairScore B392 + (tg3 B392 tags392_6 + 0) = (0) := by decide +kernel


theorem score392_3 : fastTagged4 B392 tags392_4 + 0 = (1422229416625028145720950844480) := by decide +kernel


theorem score392_4 : taggedBlock4 B392 tags392_6 = (8301362460834696114172449600000) := by decide +kernel


theorem score392_5 : Erdos23Certificate89H8.block5 B392 = (-3481716265059795840000000000000) := by decide +kernel


theorem score392_6 : taggedBlock6 B392 tags392_6 = (-1736017921158014026775531520000) := by decide +kernel


theorem score392_7 : taggedBlock7 B392 tags392_6 = (0) := by decide +kernel


theorem score392_8 : fastTagged15 B392 tags392_4 + 0 = (-19644940191631028633931623546880) := by decide +kernel


theorem score392_9 : taggedBlock9 B392 tags392_6 = (24153214324125680640000000000000) := by decide +kernel


theorem score392_10 : fastTagged21 B392 tags392_4 + 0 = (9857937135433310487152757020160) := by decide +kernel


theorem score392_11 : taggedBlock11 B392 tags392_6 = (-3508736040854795520000000000000) := by decide +kernel


theorem score392_12 : taggedBlock12 B392 tags392_6 = (74402396156629316160000000000000) := by decide +kernel


theorem score392_13 : fastTagged29 B392 tags392_3 + 0 = (-1222435808916305484373042262400) := by decide +kernel


theorem score392_14 : fastTagged30 B392 tags392_4 + 0 = (-8862966854676146134015011959040) := by decide +kernel


theorem score392_15 : fastTagged31 B392 tags392_4 + 0 = (-17253368528607910690696453647360) := by decide +kernel


theorem score392_16 : taggedBlock16 B392 tags392_6 = (0) := by decide +kernel


theorem score392_17 : fastTagged37 B392 tags392_3 + 0 = (-6838113856965004327372354080000) := by decide +kernel


theorem score392_18 : taggedBlock18 B392 tags392_6 = (17768765964241713577092507648000) := by decide +kernel


theorem score392_19 : fastTagged43 B392 tags392_4 + 0 = (6803128007324757469709147036160) := by decide +kernel


theorem score392_20 : taggedBlock20 B392 tags392_6 = (6110176967260914240000000000000) := by decide +kernel


theorem score392_21 : fastTagged48 B392 tags392_3 + 0 = (-1979744576919854560955281296000) := by decide +kernel


theorem score392_22 : fastTagged49 B392 tags392_2 + 0 = (-3150145427493488025109451328000) := by decide +kernel


theorem score392_23 : taggedBlock23 B392 tags392_6 = (-437403408887047680000000000000) := by decide +kernel


theorem score392_24 : fastTagged51 B392 tags392_2 + 0 = (-2450136497467434832940930323200) := by decide +kernel


theorem score392_25 : Erdos23Certificate89H8.block25 B392 = (-30263291508000241152000000000000) := by decide +kernel


theorem score392_26 : taggedBlock26 B392 tags392_6 = (0) := by decide +kernel


theorem score392_27 : Erdos23Certificate89H8.compressedBlock27 B392 = (-552349956892567680000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked392 : score (Erdos23Enumeration.matrix 8 0x2365b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B392 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B392 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B392 x y = Erdos23Certificate89H8Core.B392 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B392 symmetric Erdos23Certificate89H8Core.tags392_2  Erdos23Certificate89H8Core.tags392_3  Erdos23Certificate89H8Core.tags392_4  Erdos23Certificate89H8Core.tags392_6
    Erdos23Certificate89H8Core.tagsOK392_2 Erdos23Certificate89H8Core.labelsOK392_2 Erdos23Certificate89H8Core.tagsOK392_3 Erdos23Certificate89H8Core.labelsOK392_3 Erdos23Certificate89H8Core.tagsOK392_4 Erdos23Certificate89H8Core.labelsOK392_4 Erdos23Certificate89H8Core.tagsOK392_6 Erdos23Certificate89H8Core.labelsOK392_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score392_0, Erdos23Certificate89H8Core.score392_1, Erdos23Certificate89H8Core.score392_2, Erdos23Certificate89H8Core.score392_3, Erdos23Certificate89H8Core.score392_4, Erdos23Certificate89H8Core.score392_5, Erdos23Certificate89H8Core.score392_6, Erdos23Certificate89H8Core.score392_7, Erdos23Certificate89H8Core.score392_8, Erdos23Certificate89H8Core.score392_9, Erdos23Certificate89H8Core.score392_10, Erdos23Certificate89H8Core.score392_11, Erdos23Certificate89H8Core.score392_12, Erdos23Certificate89H8Core.score392_13, Erdos23Certificate89H8Core.score392_14, Erdos23Certificate89H8Core.score392_15, Erdos23Certificate89H8Core.score392_16, Erdos23Certificate89H8Core.score392_17, Erdos23Certificate89H8Core.score392_18, Erdos23Certificate89H8Core.score392_19, Erdos23Certificate89H8Core.score392_20, Erdos23Certificate89H8Core.score392_21, Erdos23Certificate89H8Core.score392_22, Erdos23Certificate89H8Core.score392_23, Erdos23Certificate89H8Core.score392_24, Erdos23Certificate89H8Core.score392_25, Erdos23Certificate89H8Core.score392_26, Erdos23Certificate89H8Core.score392_27]
  decide +kernel

end Erdos23Certificate89H8
