import Erdos23Certificate89H8AcceleratedScoreQuadratic

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B95 : Matrix 8 := fromRows 8 #[6, 201, 209, 34, 36, 24, 6, 6]

def tags95_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (1, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK95_2 : checkFootprintTags B95 2 tags95_2 = true := by decide +kernel
theorem labelsOK95_2 : checkTagLabels models2 tags95_2 = true := by decide +kernel

def tags95_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [1, 0, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (0, [0, 3, 7]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (3, [7, 1, 2]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (3, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (1, [1, 7, 4]), (1, [1, 6, 5]), (1, [1, 7, 5]), (3, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (1, [2, 7, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK95_3 : checkFootprintTags B95 3 tags95_3 = true := by decide +kernel
theorem labelsOK95_3 : checkTagLabels models3 tags95_3 = true := by decide +kernel

def tags95_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (30, [0, 7, 1, 2]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (11, [1, 0, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [1, 0, 7, 4]), (3, [1, 0, 6, 5]), (3, [1, 0, 7, 5]), (11, [1, 0, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (3, [2, 0, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (3, [2, 0, 7, 5]), (11, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [3, 5, 0, 6]), (1, [3, 5, 0, 7]), (0, [0, 3, 6, 7]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (13, [1, 7, 2, 3]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (13, [2, 7, 1, 4]), (3, [6, 1, 2, 5]), (3, [7, 1, 2, 5]), (30, [1, 2, 6, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (3, [1, 3, 7, 4]), (13, [1, 3, 5, 6]), (13, [1, 3, 5, 7]), (11, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (12, [1, 4, 5, 7]), (3, [1, 6, 7, 4]), (3, [1, 6, 7, 5]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (3, [2, 4, 7, 3]), (12, [2, 3, 5, 6]), (12, [2, 3, 5, 7]), (3, [2, 6, 7, 3]), (13, [2, 4, 5, 6]), (13, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (3, [2, 6, 7, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK95_4 : checkFootprintTags B95 4 tags95_4 = true := by decide +kernel
theorem labelsOK95_4 : checkTagLabels models4 tags95_4 = true := by decide +kernel

def tags95_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1182, [1, 2, 0, 7, 4, 3]), (3298, [1, 2, 3, 5, 0, 6]), (3298, [1, 2, 3, 5, 0, 7]), (1246, [1, 2, 0, 6, 7, 3]), (3298, [2, 1, 4, 5, 0, 6]), (3298, [2, 1, 4, 5, 0, 7]), (1246, [2, 1, 0, 6, 7, 4]), (222, [1, 2, 0, 6, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (1110, [1, 5, 3, 4, 0, 7]), (75, [1, 0, 3, 6, 7, 4]), (1101, [1, 3, 5, 0, 6, 7]), (1100, [1, 4, 5, 0, 6, 7]), (1110, [2, 5, 4, 3, 0, 6]), (1110, [2, 5, 4, 3, 0, 7]), (75, [2, 0, 4, 6, 7, 3]), (1100, [2, 3, 5, 0, 6, 7]), (1101, [2, 4, 5, 0, 6, 7]), (3, [5, 3, 4, 0, 6, 7]), (3440, [1, 2, 5, 4, 3, 6]), (3440, [1, 2, 5, 4, 3, 7]), (1182, [1, 2, 6, 7, 4, 3]), (3298, [1, 2, 3, 5, 6, 7]), (3298, [2, 1, 4, 5, 6, 7]), (1110, [1, 5, 3, 4, 6, 7]), (1110, [2, 5, 4, 3, 6, 7])]
theorem tagsOK95_6 : checkFootprintTags B95 6 tags95_6 = true := by decide +kernel
theorem labelsOK95_6 : checkTagLabels models6 tags95_6 = true := by decide +kernel


theorem score95_0 : Erdos23Certificate89H8.block0 B95 = (-21796682915108344320000000000000) := by decide +kernel


theorem score95_1 : fastTagged1 B95 tags95_4 + 0 = (-16715470306398167389870896249600) := by decide +kernel


theorem score95_2 : Erdos23Certificate89H8.independentPairScore B95 + (tg3 B95 tags95_6 + 0) = (0) := by decide +kernel


theorem score95_3 : fastTagged4 B95 tags95_4 + 0 = (3245356247545866633199080540480) := by decide +kernel


theorem score95_4 : taggedBlock4 B95 tags95_6 = (0) := by decide +kernel


theorem score95_5 : Erdos23Certificate89H8.block5 B95 = (4328994607422186240000000000000) := by decide +kernel


theorem score95_6 : taggedBlock6 B95 tags95_6 = (-20341452038331765747369325824000) := by decide +kernel


theorem score95_7 : taggedBlock7 B95 tags95_6 = (31451336655108688977043714560000) := by decide +kernel


theorem score95_8 : fastTagged15 B95 tags95_4 + 0 = (14450134906547966744180949680640) := by decide +kernel


theorem score95_9 : taggedBlock9 B95 tags95_6 = (0) := by decide +kernel


theorem score95_10 : fastTagged21 B95 tags95_4 + 0 = (-7137606911625748156282791528960) := by decide +kernel


theorem score95_11 : taggedBlock11 B95 tags95_6 = (768083666377356397180151424000) := by decide +kernel


theorem score95_12 : taggedBlock12 B95 tags95_6 = (0) := by decide +kernel


theorem score95_13 : fastTagged29 B95 tags95_3 + 0 = (-16636517290996460417759211936000) := by decide +kernel


theorem score95_14 : fastTagged30 B95 tags95_4 + 0 = (-9100047723712421528743901844480) := by decide +kernel


theorem score95_15 : fastTagged31 B95 tags95_4 + 0 = (-18355404927146069525535108771840) := by decide +kernel


theorem score95_16 : taggedBlock16 B95 tags95_6 = (-11069207952128759179216229760000) := by decide +kernel


theorem score95_17 : fastTagged37 B95 tags95_3 + 0 = (-16245661997589357729554542137600) := by decide +kernel


theorem score95_18 : taggedBlock18 B95 tags95_6 = (61803569707278759360000000000000) := by decide +kernel


theorem score95_19 : fastTagged43 B95 tags95_4 + 0 = (-14891570052326975843098383859200) := by decide +kernel


theorem score95_20 : taggedBlock20 B95 tags95_6 = (16920151431782417280000000000000) := by decide +kernel


theorem score95_21 : fastTagged48 B95 tags95_3 + 0 = (23349930073538990783070848284800) := by decide +kernel


theorem score95_22 : quadFast49 B95 tags95_2 + 0 = (-4580994173951811302607900672000) := by decide +kernel


theorem score95_23 : taggedBlock23 B95 tags95_6 = (0) := by decide +kernel


theorem score95_24 : fastTagged51 B95 tags95_2 + 0 = (-2169044696068890924422068761600) := by decide +kernel


theorem score95_25 : Erdos23Certificate89H8.block25 B95 = (2682834821615950848000000000000) := by decide +kernel


theorem score95_26 : taggedBlock26 B95 tags95_6 = (0) := by decide +kernel


theorem score95_27 : Erdos23Certificate89H8.compressedBlock27 B95 = (-46330795859927040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked95 : score (Erdos23Enumeration.matrix 8 0xc36113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B95 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B95 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B95 x y = Erdos23Certificate89H8Core.B95 y x
    decide +kernel
  rw [acceleratedScoreQuadratic_eq Erdos23Certificate89H8Core.B95 symmetric Erdos23Certificate89H8Core.tags95_2  Erdos23Certificate89H8Core.tags95_3  Erdos23Certificate89H8Core.tags95_4  Erdos23Certificate89H8Core.tags95_6
    Erdos23Certificate89H8Core.tagsOK95_2 Erdos23Certificate89H8Core.labelsOK95_2 Erdos23Certificate89H8Core.tagsOK95_3 Erdos23Certificate89H8Core.labelsOK95_3 Erdos23Certificate89H8Core.tagsOK95_4 Erdos23Certificate89H8Core.labelsOK95_4 Erdos23Certificate89H8Core.tagsOK95_6 Erdos23Certificate89H8Core.labelsOK95_6]
  unfold acceleratedScoreQuadratic
  rw [Erdos23Certificate89H8Core.score95_0, Erdos23Certificate89H8Core.score95_1, Erdos23Certificate89H8Core.score95_2, Erdos23Certificate89H8Core.score95_3, Erdos23Certificate89H8Core.score95_4, Erdos23Certificate89H8Core.score95_5, Erdos23Certificate89H8Core.score95_6, Erdos23Certificate89H8Core.score95_7, Erdos23Certificate89H8Core.score95_8, Erdos23Certificate89H8Core.score95_9, Erdos23Certificate89H8Core.score95_10, Erdos23Certificate89H8Core.score95_11, Erdos23Certificate89H8Core.score95_12, Erdos23Certificate89H8Core.score95_13, Erdos23Certificate89H8Core.score95_14, Erdos23Certificate89H8Core.score95_15, Erdos23Certificate89H8Core.score95_16, Erdos23Certificate89H8Core.score95_17, Erdos23Certificate89H8Core.score95_18, Erdos23Certificate89H8Core.score95_19, Erdos23Certificate89H8Core.score95_20, Erdos23Certificate89H8Core.score95_21, Erdos23Certificate89H8Core.score95_22, Erdos23Certificate89H8Core.score95_23, Erdos23Certificate89H8Core.score95_24, Erdos23Certificate89H8Core.score95_25, Erdos23Certificate89H8Core.score95_26, Erdos23Certificate89H8Core.score95_27]
  decide +kernel

end Erdos23Certificate89H8

