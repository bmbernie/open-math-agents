import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B403 : Matrix 8 := fromRows 8 #[230, 25, 25, 102, 102, 25, 25, 1]

def tags403_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (0, [3, 7]), (1, [4, 5]), (1, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK403_2 : checkFootprintTags B403 2 tags403_2 = true := by decide +kernel
theorem labelsOK403_2 : checkTagLabels models2 tags403_2 = true := by decide +kernel

def tags403_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (3, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (3, [6, 0, 3]), (1, [0, 7, 3]), (3, [5, 0, 4]), (3, [6, 0, 4]), (1, [0, 7, 4]), (3, [0, 5, 6]), (3, [0, 5, 7]), (3, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (1, [1, 3, 7]), (3, [4, 1, 5]), (3, [4, 1, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (3, [3, 2, 6]), (1, [2, 3, 7]), (3, [4, 2, 5]), (3, [4, 2, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (3, [5, 3, 4]), (3, [6, 3, 4]), (0, [3, 4, 7]), (3, [3, 5, 6]), (1, [3, 5, 7]), (1, [3, 6, 7]), (3, [4, 5, 6]), (1, [4, 5, 7]), (1, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK403_3 : checkFootprintTags B403 3 tags403_3 = true := by decide +kernel
theorem labelsOK403_3 : checkTagLabels models3 tags403_3 = true := by decide +kernel

def tags403_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (11, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (30, [0, 3, 1, 6]), (13, [0, 1, 3, 7]), (30, [0, 4, 1, 5]), (30, [0, 4, 1, 6]), (13, [0, 1, 4, 7]), (11, [0, 1, 5, 6]), (11, [0, 1, 5, 7]), (11, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (30, [0, 3, 2, 6]), (13, [0, 2, 3, 7]), (30, [0, 4, 2, 5]), (30, [0, 4, 2, 6]), (13, [0, 2, 4, 7]), (11, [0, 2, 5, 6]), (11, [0, 2, 5, 7]), (11, [0, 2, 6, 7]), (11, [5, 0, 3, 4]), (11, [6, 0, 3, 4]), (1, [0, 7, 3, 4]), (30, [0, 3, 5, 6]), (13, [0, 5, 3, 7]), (13, [0, 6, 3, 7]), (30, [0, 4, 5, 6]), (13, [0, 5, 4, 7]), (13, [0, 6, 4, 7]), (11, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (11, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (11, [4, 1, 2, 5]), (11, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (30, [1, 5, 3, 4]), (30, [1, 6, 3, 4]), (3, [1, 3, 4, 7]), (11, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (3, [3, 1, 6, 7]), (11, [4, 1, 5, 6]), (3, [4, 1, 5, 7]), (3, [4, 1, 6, 7]), (0, [1, 5, 6, 7]), (30, [2, 5, 3, 4]), (30, [2, 6, 3, 4]), (3, [2, 3, 4, 7]), (11, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (3, [3, 2, 6, 7]), (11, [4, 2, 5, 6]), (3, [4, 2, 5, 7]), (3, [4, 2, 6, 7]), (0, [2, 5, 6, 7]), (30, [3, 4, 5, 6]), (3, [5, 3, 4, 7]), (3, [6, 3, 4, 7]), (3, [3, 5, 6, 7]), (3, [4, 5, 6, 7])]
theorem tagsOK403_4 : checkFootprintTags B403 4 tags403_4 = true := by decide +kernel
theorem labelsOK403_4 : checkTagLabels models4 tags403_4 = true := by decide +kernel

def tags403_6 : List (RootTag 8) := [(7672, [0, 3, 4, 1, 2, 5]), (7672, [0, 3, 4, 1, 2, 6]), (3302, [1, 2, 0, 7, 3, 4]), (3294, [0, 3, 1, 2, 5, 6]), (1246, [0, 3, 1, 2, 5, 7]), (1246, [0, 3, 1, 2, 6, 7]), (3294, [0, 4, 1, 2, 5, 6]), (1246, [0, 4, 1, 2, 5, 7]), (1246, [0, 4, 1, 2, 6, 7]), (1099, [0, 1, 2, 5, 6, 7]), (7672, [0, 3, 4, 1, 5, 6]), (3302, [1, 5, 0, 7, 3, 4]), (3302, [1, 6, 0, 7, 3, 4]), (1246, [0, 3, 1, 5, 6, 7]), (1246, [0, 4, 1, 5, 6, 7]), (7672, [0, 3, 4, 2, 5, 6]), (3302, [2, 5, 0, 7, 3, 4]), (3302, [2, 6, 0, 7, 3, 4]), (1246, [0, 3, 2, 5, 6, 7]), (1246, [0, 4, 2, 5, 6, 7]), (3302, [5, 6, 0, 7, 3, 4]), (3294, [3, 4, 1, 2, 5, 6]), (222, [3, 4, 1, 2, 5, 7]), (222, [3, 4, 1, 2, 6, 7]), (75, [3, 1, 2, 5, 6, 7]), (75, [4, 1, 2, 5, 6, 7]), (222, [3, 4, 1, 5, 6, 7]), (222, [3, 4, 2, 5, 6, 7])]
theorem tagsOK403_6 : checkFootprintTags B403 6 tags403_6 = true := by decide +kernel
theorem labelsOK403_6 : checkTagLabels models6 tags403_6 = true := by decide +kernel


theorem score403_0 : Erdos23Certificate89H8.block0 B403 = (-60412853434001080320000000000000) := by decide +kernel


theorem score403_1 : fastTagged1 B403 tags403_4 + 0 = (0) := by decide +kernel


theorem score403_2 : Erdos23Certificate89H8.independentPairScore B403 + (tg3 B403 tags403_6 + 0) = (0) := by decide +kernel


theorem score403_3 : fastTagged4 B403 tags403_4 + 0 = (2724241202999105710484540148480) := by decide +kernel


theorem score403_4 : taggedBlock4 B403 tags403_6 = (0) := by decide +kernel


theorem score403_5 : Erdos23Certificate89H8.block5 B403 = (-8629736820747356160000000000000) := by decide +kernel


theorem score403_6 : taggedBlock6 B403 tags403_6 = (57543285140935542473235701760000) := by decide +kernel


theorem score403_7 : taggedBlock7 B403 tags403_6 = (0) := by decide +kernel


theorem score403_8 : fastTagged15 B403 tags403_4 + 0 = (14011454771503657911319144181760) := by decide +kernel


theorem score403_9 : taggedBlock9 B403 tags403_6 = (0) := by decide +kernel


theorem score403_10 : fastTagged21 B403 tags403_4 + 0 = (4910646137409689984345364480000) := by decide +kernel


theorem score403_11 : taggedBlock11 B403 tags403_6 = (-8663545779888384000000000000000) := by decide +kernel


theorem score403_12 : taggedBlock12 B403 tags403_6 = (-43679062150261655040000000000000) := by decide +kernel


theorem score403_13 : fastTagged29 B403 tags403_3 + 0 = (5600477178108059940751189824000) := by decide +kernel


theorem score403_14 : fastTagged30 B403 tags403_4 + 0 = (11236328141804740517261596416000) := by decide +kernel


theorem score403_15 : fastTagged31 B403 tags403_4 + 0 = (20087361559955293766404063557120) := by decide +kernel


theorem score403_16 : taggedBlock16 B403 tags403_6 = (0) := by decide +kernel


theorem score403_17 : fastTagged37 B403 tags403_3 + 0 = (14216233381109909472335957683200) := by decide +kernel


theorem score403_18 : taggedBlock18 B403 tags403_6 = (55278541277450165291100599808000) := by decide +kernel


theorem score403_19 : fastTagged43 B403 tags403_4 + 0 = (-8295843812820515239375507875840) := by decide +kernel


theorem score403_20 : taggedBlock20 B403 tags403_6 = (-25742118011534749440000000000000) := by decide +kernel


theorem score403_21 : fastTagged48 B403 tags403_3 + 0 = (-9272608486145110730485789804800) := by decide +kernel


theorem score403_22 : fastTagged49 B403 tags403_2 + 0 = (4548591037848088369085536512000) := by decide +kernel


theorem score403_23 : taggedBlock23 B403 tags403_6 = (0) := by decide +kernel


theorem score403_24 : fastTagged51 B403 tags403_2 + 0 = (-1759046337624885993425676211200) := by decide +kernel


theorem score403_25 : Erdos23Certificate89H8.block25 B403 = (-37250382483370603008000000000000) := by decide +kernel


theorem score403_26 : taggedBlock26 B403 tags403_6 = (503847404976706560000000000000) := by decide +kernel


theorem score403_27 : Erdos23Certificate89H8.compressedBlock27 B403 = (184961224097052480000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked403 : score (Erdos23Enumeration.matrix 8 0x2ce5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B403 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B403 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B403 x y = Erdos23Certificate89H8Core.B403 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B403 symmetric Erdos23Certificate89H8Core.tags403_2  Erdos23Certificate89H8Core.tags403_3  Erdos23Certificate89H8Core.tags403_4  Erdos23Certificate89H8Core.tags403_6
    Erdos23Certificate89H8Core.tagsOK403_2 Erdos23Certificate89H8Core.labelsOK403_2 Erdos23Certificate89H8Core.tagsOK403_3 Erdos23Certificate89H8Core.labelsOK403_3 Erdos23Certificate89H8Core.tagsOK403_4 Erdos23Certificate89H8Core.labelsOK403_4 Erdos23Certificate89H8Core.tagsOK403_6 Erdos23Certificate89H8Core.labelsOK403_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score403_0, Erdos23Certificate89H8Core.score403_1, Erdos23Certificate89H8Core.score403_2, Erdos23Certificate89H8Core.score403_3, Erdos23Certificate89H8Core.score403_4, Erdos23Certificate89H8Core.score403_5, Erdos23Certificate89H8Core.score403_6, Erdos23Certificate89H8Core.score403_7, Erdos23Certificate89H8Core.score403_8, Erdos23Certificate89H8Core.score403_9, Erdos23Certificate89H8Core.score403_10, Erdos23Certificate89H8Core.score403_11, Erdos23Certificate89H8Core.score403_12, Erdos23Certificate89H8Core.score403_13, Erdos23Certificate89H8Core.score403_14, Erdos23Certificate89H8Core.score403_15, Erdos23Certificate89H8Core.score403_16, Erdos23Certificate89H8Core.score403_17, Erdos23Certificate89H8Core.score403_18, Erdos23Certificate89H8Core.score403_19, Erdos23Certificate89H8Core.score403_20, Erdos23Certificate89H8Core.score403_21, Erdos23Certificate89H8Core.score403_22, Erdos23Certificate89H8Core.score403_23, Erdos23Certificate89H8Core.score403_24, Erdos23Certificate89H8Core.score403_25, Erdos23Certificate89H8Core.score403_26, Erdos23Certificate89H8Core.score403_27]
  decide +kernel

end Erdos23Certificate89H8
