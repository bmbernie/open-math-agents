import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B102 : Matrix 8 := fromRows 8 #[134, 73, 81, 34, 36, 152, 6, 33]

def tags102_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (1, [5, 7]), (0, [6, 7])]
theorem tagsOK102_2 : checkFootprintTags B102 2 tags102_2 = true := by decide +kernel
theorem labelsOK102_2 : checkTagLabels models2 tags102_2 = true := by decide +kernel

def tags102_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (3, [7, 0, 5]), (1, [0, 7, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (1, [5, 7, 1]), (1, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (1, [5, 7, 2]), (1, [2, 6, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (3, [5, 3, 7]), (0, [3, 6, 7]), (1, [4, 5, 6]), (3, [5, 4, 7]), (0, [4, 6, 7]), (1, [5, 7, 6])]
theorem tagsOK102_3 : checkFootprintTags B102 3 tags102_3 = true := by decide +kernel
theorem labelsOK102_3 : checkTagLabels models3 tags102_3 = true := by decide +kernel

def tags102_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (3, [1, 0, 6, 5]), (13, [0, 7, 5, 1]), (13, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (3, [0, 2, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (13, [0, 7, 5, 2]), (13, [0, 2, 6, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (1, [3, 5, 0, 6]), (13, [5, 7, 0, 3]), (1, [0, 7, 3, 6]), (1, [4, 5, 0, 6]), (13, [5, 7, 0, 4]), (1, [0, 7, 4, 6]), (3, [7, 0, 5, 6]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (1, [5, 7, 1, 2]), (3, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (13, [3, 5, 7, 1]), (3, [1, 3, 6, 7]), (12, [1, 4, 5, 6]), (3, [5, 4, 7, 1]), (1, [1, 6, 4, 7]), (12, [1, 5, 7, 6]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (3, [5, 3, 7, 2]), (1, [2, 6, 3, 7]), (13, [2, 4, 5, 6]), (13, [4, 5, 7, 2]), (3, [2, 4, 6, 7]), (12, [2, 5, 7, 6]), (3, [5, 3, 4, 6]), (11, [5, 3, 4, 7]), (0, [3, 4, 6, 7]), (3, [5, 3, 7, 6]), (3, [5, 4, 7, 6])]
theorem tagsOK102_4 : checkFootprintTags B102 4 tags102_4 = true := by decide +kernel
theorem labelsOK102_4 : checkTagLabels models4 tags102_4 = true := by decide +kernel

def tags102_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1187, [0, 1, 2, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1260, [0, 3, 5, 7, 1, 2]), (1197, [0, 1, 6, 2, 3, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1260, [0, 4, 5, 7, 2, 1]), (1197, [0, 2, 6, 1, 4, 7]), (3298, [0, 6, 7, 5, 1, 2]), (1110, [1, 5, 3, 4, 0, 6]), (1260, [5, 0, 1, 3, 7, 4]), (77, [1, 0, 7, 3, 6, 4]), (1260, [1, 5, 7, 0, 3, 6]), (1196, [1, 5, 7, 0, 4, 6]), (1110, [2, 5, 4, 3, 0, 6]), (1260, [5, 0, 2, 4, 7, 3]), (77, [2, 0, 7, 4, 6, 3]), (1196, [2, 5, 7, 0, 3, 6]), (1260, [2, 5, 7, 0, 4, 6]), (77, [5, 7, 0, 3, 4, 6]), (3440, [1, 2, 5, 4, 3, 6]), (1187, [5, 3, 4, 2, 1, 7]), (86, [1, 2, 6, 4, 3, 7]), (1196, [5, 6, 1, 3, 2, 7]), (1196, [5, 6, 2, 4, 1, 7]), (1110, [5, 1, 3, 6, 4, 7]), (1110, [5, 2, 4, 6, 3, 7])]
theorem tagsOK102_6 : checkFootprintTags B102 6 tags102_6 = true := by decide +kernel
theorem labelsOK102_6 : checkTagLabels models6 tags102_6 = true := by decide +kernel


theorem score102_0 : Erdos23Certificate89H8.block0 B102 = (-21796682915108344320000000000000) := by decide +kernel


theorem score102_1 : fastTagged1 B102 tags102_4 + 0 = (6161352814143555768373865616000) := by decide +kernel


theorem score102_2 : Erdos23Certificate89H8.independentPairScore B102 + (tg3 B102 tags102_6 + 0) = (0) := by decide +kernel


theorem score102_3 : fastTagged4 B102 tags102_4 + 0 = (364271049027596807715723572160) := by decide +kernel


theorem score102_4 : taggedBlock4 B102 tags102_6 = (0) := by decide +kernel


theorem score102_5 : Erdos23Certificate89H8.block5 B102 = (-175912240530660480000000000000) := by decide +kernel


theorem score102_6 : taggedBlock6 B102 tags102_6 = (0) := by decide +kernel


theorem score102_7 : taggedBlock7 B102 tags102_6 = (3719793043972411078280154624000) := by decide +kernel


theorem score102_8 : fastTagged15 B102 tags102_4 + 0 = (-1241235763270215082967405571840) := by decide +kernel


theorem score102_9 : taggedBlock9 B102 tags102_6 = (47862744755634990720000000000000) := by decide +kernel


theorem score102_10 : fastTagged21 B102 tags102_4 + 0 = (-6803246795312916516797058170880) := by decide +kernel


theorem score102_11 : taggedBlock11 B102 tags102_6 = (-12285475670754914322940793856000) := by decide +kernel


theorem score102_12 : taggedBlock12 B102 tags102_6 = (-92736480489821211025604160000) := by decide +kernel


theorem score102_13 : memoGram29 B102 tags102_3 + 0 = (-2641852150530468770228937926400) := by decide +kernel


theorem score102_14 : fastTagged30 B102 tags102_4 + 0 = (2009020268115125615810676142080) := by decide +kernel


theorem score102_15 : fastTagged31 B102 tags102_4 + 0 = (-4486641021331324101304175335680) := by decide +kernel


theorem score102_16 : taggedBlock16 B102 tags102_6 = (-238306205056550400000000000000) := by decide +kernel


theorem score102_17 : memoGram37 B102 tags102_3 + 0 = (1576778454078900488823032841600) := by decide +kernel


theorem score102_18 : taggedBlock18 B102 tags102_6 = (15332539058784984960000000000000) := by decide +kernel


theorem score102_19 : fastTagged43 B102 tags102_4 + 0 = (491616293878350287058913966080) := by decide +kernel


theorem score102_20 : taggedBlock20 B102 tags102_6 = (-7264230526551398400000000000000) := by decide +kernel


theorem score102_21 : memoGram48 B102 tags102_3 + 0 = (5120856732043269772236127353600) := by decide +kernel


theorem score102_22 : quadFast49 B102 tags102_2 + 0 = (-2529412151844238034496689952000) := by decide +kernel


theorem score102_23 : taggedBlock23 B102 tags102_6 = (0) := by decide +kernel


theorem score102_24 : memoGram51 B102 tags102_2 + 0 = (-294455585642213985706677945600) := by decide +kernel


theorem score102_25 : Erdos23Certificate89H8.block25 B102 = (-12516096239378379648000000000000) := by decide +kernel


theorem score102_26 : taggedBlock26 B102 tags102_6 = (0) := by decide +kernel


theorem score102_27 : Erdos23Certificate89H8.compressedBlock27 B102 = (-10418706197795649600000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked102 : score (Erdos23Enumeration.matrix 8 0x4236113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B102 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B102 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B102 x y = Erdos23Certificate89H8Core.B102 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B102 symmetric Erdos23Certificate89H8Core.tags102_2  Erdos23Certificate89H8Core.tags102_3  Erdos23Certificate89H8Core.tags102_4  Erdos23Certificate89H8Core.tags102_6
    Erdos23Certificate89H8Core.tagsOK102_2 Erdos23Certificate89H8Core.labelsOK102_2 Erdos23Certificate89H8Core.tagsOK102_3 Erdos23Certificate89H8Core.labelsOK102_3 Erdos23Certificate89H8Core.tagsOK102_4 Erdos23Certificate89H8Core.labelsOK102_4 Erdos23Certificate89H8Core.tagsOK102_6 Erdos23Certificate89H8Core.labelsOK102_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score102_0, Erdos23Certificate89H8Core.score102_1, Erdos23Certificate89H8Core.score102_2, Erdos23Certificate89H8Core.score102_3, Erdos23Certificate89H8Core.score102_4, Erdos23Certificate89H8Core.score102_5, Erdos23Certificate89H8Core.score102_6, Erdos23Certificate89H8Core.score102_7, Erdos23Certificate89H8Core.score102_8, Erdos23Certificate89H8Core.score102_9, Erdos23Certificate89H8Core.score102_10, Erdos23Certificate89H8Core.score102_11, Erdos23Certificate89H8Core.score102_12, Erdos23Certificate89H8Core.score102_13, Erdos23Certificate89H8Core.score102_14, Erdos23Certificate89H8Core.score102_15, Erdos23Certificate89H8Core.score102_16, Erdos23Certificate89H8Core.score102_17, Erdos23Certificate89H8Core.score102_18, Erdos23Certificate89H8Core.score102_19, Erdos23Certificate89H8Core.score102_20, Erdos23Certificate89H8Core.score102_21, Erdos23Certificate89H8Core.score102_22, Erdos23Certificate89H8Core.score102_23, Erdos23Certificate89H8Core.score102_24, Erdos23Certificate89H8Core.score102_25, Erdos23Certificate89H8Core.score102_26, Erdos23Certificate89H8Core.score102_27]
  decide +kernel

end Erdos23Certificate89H8
