import Erdos23Certificate89H8AcceleratedScoreHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B104 : Matrix 8 := fromRows 8 #[134, 73, 81, 34, 36, 24, 134, 65]

def tags104_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (1, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (1, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (1, [6, 7])]
theorem tagsOK104_2 : checkFootprintTags B104 2 tags104_2 = true := by decide +kernel
theorem labelsOK104_2 : checkTagLabels models2 tags104_2 = true := by decide +kernel

def tags104_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (3, [1, 0, 6]), (3, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [0, 2, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (0, [0, 3, 6]), (1, [0, 7, 3]), (1, [4, 5, 0]), (0, [0, 4, 6]), (1, [0, 7, 4]), (0, [0, 5, 6]), (1, [0, 7, 5]), (3, [7, 0, 6]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (3, [6, 1, 2]), (0, [1, 2, 7]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [1, 3, 6]), (1, [1, 3, 7]), (1, [4, 5, 1]), (1, [1, 6, 4]), (0, [1, 4, 7]), (1, [1, 6, 5]), (0, [1, 5, 7]), (3, [6, 1, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (1, [2, 6, 3]), (0, [2, 3, 7]), (3, [4, 2, 5]), (3, [2, 4, 6]), (1, [2, 4, 7]), (1, [2, 6, 5]), (0, [2, 5, 7]), (3, [6, 2, 7]), (3, [5, 3, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (1, [6, 7, 3]), (1, [4, 5, 6]), (1, [4, 5, 7]), (1, [6, 7, 4]), (1, [6, 7, 5])]
theorem tagsOK104_3 : checkFootprintTags B104 3 tags104_3 = true := by decide +kernel
theorem labelsOK104_3 : checkTagLabels models3 tags104_3 = true := by decide +kernel

def tags104_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (30, [0, 6, 1, 2]), (11, [0, 1, 2, 7]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (11, [1, 0, 3, 6]), (13, [0, 1, 3, 7]), (12, [0, 4, 5, 1]), (3, [1, 0, 6, 4]), (3, [0, 1, 7, 4]), (3, [1, 0, 6, 5]), (3, [0, 1, 7, 5]), (30, [0, 6, 1, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (3, [2, 0, 6, 3]), (3, [0, 2, 7, 3]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (13, [0, 2, 4, 7]), (3, [2, 0, 6, 5]), (3, [0, 2, 7, 5]), (30, [0, 6, 2, 7]), (3, [5, 3, 4, 0]), (0, [0, 3, 4, 6]), (1, [0, 7, 3, 4]), (1, [3, 5, 0, 6]), (12, [0, 3, 5, 7]), (3, [7, 0, 6, 3]), (1, [4, 5, 0, 6]), (12, [0, 4, 5, 7]), (3, [7, 0, 6, 4]), (3, [7, 0, 6, 5]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [1, 6, 2, 3]), (1, [1, 3, 2, 7]), (3, [4, 2, 5, 1]), (13, [2, 6, 1, 4]), (1, [2, 4, 1, 7]), (3, [6, 1, 2, 5]), (0, [1, 2, 5, 7]), (11, [6, 1, 2, 7]), (13, [3, 5, 4, 1]), (3, [1, 3, 6, 4]), (1, [1, 3, 4, 7]), (13, [1, 3, 5, 6]), (3, [3, 1, 5, 7]), (13, [1, 6, 7, 3]), (12, [1, 4, 5, 6]), (1, [4, 5, 1, 7]), (3, [6, 1, 7, 4]), (3, [6, 1, 7, 5]), (13, [4, 5, 3, 2]), (3, [2, 4, 6, 3]), (1, [2, 4, 3, 7]), (12, [2, 3, 5, 6]), (1, [3, 5, 2, 7]), (3, [6, 2, 7, 3]), (13, [2, 4, 5, 6]), (3, [4, 2, 5, 7]), (13, [2, 6, 7, 4]), (3, [6, 2, 7, 5]), (3, [5, 3, 4, 6]), (3, [5, 3, 4, 7]), (1, [6, 7, 3, 4]), (12, [3, 6, 7, 5]), (12, [4, 6, 7, 5])]
theorem tagsOK104_4 : checkFootprintTags B104 4 tags104_4 = true := by decide +kernel
theorem labelsOK104_4 : checkTagLabels models4 tags104_4 = true := by decide +kernel

def tags104_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1182, [1, 2, 0, 6, 4, 3]), (1187, [0, 1, 2, 4, 3, 7]), (3298, [1, 2, 3, 5, 0, 6]), (1110, [0, 3, 1, 5, 2, 7]), (3302, [0, 6, 1, 3, 2, 7]), (3298, [2, 1, 4, 5, 0, 6]), (1110, [0, 4, 2, 5, 1, 7]), (3302, [0, 6, 2, 4, 1, 7]), (222, [0, 6, 1, 2, 7, 5]), (1110, [1, 5, 3, 4, 0, 6]), (1196, [0, 5, 3, 1, 4, 7]), (94, [1, 7, 0, 6, 3, 4]), (3298, [1, 7, 3, 5, 0, 6]), (3296, [0, 6, 4, 5, 1, 7]), (1110, [2, 5, 4, 3, 0, 6]), (1196, [0, 5, 4, 2, 3, 7]), (94, [2, 7, 0, 6, 4, 3]), (3296, [0, 6, 3, 5, 2, 7]), (3298, [2, 7, 4, 5, 0, 6]), (1108, [5, 7, 0, 6, 3, 4]), (3440, [1, 2, 5, 4, 3, 6]), (86, [3, 4, 5, 2, 1, 7]), (1187, [6, 1, 2, 4, 3, 7]), (1110, [6, 3, 1, 5, 2, 7]), (1110, [6, 4, 2, 5, 1, 7]), (1196, [5, 6, 1, 3, 7, 4]), (1196, [5, 6, 2, 4, 7, 3])]
theorem tagsOK104_6 : checkFootprintTags B104 6 tags104_6 = true := by decide +kernel
theorem labelsOK104_6 : checkTagLabels models6 tags104_6 = true := by decide +kernel


theorem score104_0 : Erdos23Certificate89H8.block0 B104 = (-21796682915108344320000000000000) := by decide +kernel


theorem score104_1 : fastTagged1 B104 tags104_4 + 0 = (23379765484445409124042735599360) := by decide +kernel


theorem score104_2 : Erdos23Certificate89H8.independentPairScore B104 + (tg3 B104 tags104_6 + 0) = (0) := by decide +kernel


theorem score104_3 : fastTagged4 B104 tags104_4 + 0 = (296975769455671317707453271360) := by decide +kernel


theorem score104_4 : taggedBlock4 B104 tags104_6 = (-46939844287902105354640041216000) := by decide +kernel


theorem score104_5 : Erdos23Certificate89H8.block5 B104 = (-684396638167334400000000000000) := by decide +kernel


theorem score104_6 : taggedBlock6 B104 tags104_6 = (2235750099115931556287754240000) := by decide +kernel


theorem score104_7 : taggedBlock7 B104 tags104_6 = (-15443896267822053827749149504000) := by decide +kernel


theorem score104_8 : fastTagged15 B104 tags104_4 + 0 = (-13447871005109489394026565156480) := by decide +kernel


theorem score104_9 : taggedBlock9 B104 tags104_6 = (214886457318234240000000000000) := by decide +kernel


theorem score104_10 : fastTagged21 B104 tags104_4 + 0 = (-1998587725459710192281689205760) := by decide +kernel


theorem score104_11 : taggedBlock11 B104 tags104_6 = (54442842406290144453775822848000) := by decide +kernel


theorem score104_12 : taggedBlock12 B104 tags104_6 = (51720642438057639832189840128000) := by decide +kernel


theorem score104_13 : memoGram29 B104 tags104_3 + 0 = (4254755804337598611944224147200) := by decide +kernel


theorem score104_14 : fastTagged30 B104 tags104_4 + 0 = (1571592363714291818954724848640) := by decide +kernel


theorem score104_15 : fastTagged31 B104 tags104_4 + 0 = (-61099821850559579903062410240) := by decide +kernel


theorem score104_16 : taggedBlock16 B104 tags104_6 = (-679935733836226560000000000000) := by decide +kernel


theorem score104_17 : memoGram37 B104 tags104_3 + 0 = (8555472756143411620477262630400) := by decide +kernel


theorem score104_18 : taggedBlock18 B104 tags104_6 = (-16713658518139820160000000000000) := by decide +kernel


theorem score104_19 : fastTagged43 B104 tags104_4 + 0 = (334290440316308756864509981440) := by decide +kernel


theorem score104_20 : taggedBlock20 B104 tags104_6 = (-6958012922664693120000000000000) := by decide +kernel


theorem score104_21 : memoGram48 B104 tags104_3 + 0 = (-1919996250978135107893753545600) := by decide +kernel


theorem score104_22 : quadFast49 B104 tags104_2 + 0 = (-2759099204210567408003566368000) := by decide +kernel


theorem score104_23 : taggedBlock23 B104 tags104_6 = (0) := by decide +kernel


theorem score104_24 : memoGram51 B104 tags104_2 + 0 = (-570673209804664504926672345600) := by decide +kernel


theorem score104_25 : Erdos23Certificate89H8.block25 B104 = (-18161832413124360576000000000000) := by decide +kernel


theorem score104_26 : taggedBlock26 B104 tags104_6 = (0) := by decide +kernel


theorem score104_27 : Erdos23Certificate89H8.compressedBlock27 B104 = (1023621021030263040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked104 : score (Erdos23Enumeration.matrix 8 0x8236113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B104 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B104 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B104 x y = Erdos23Certificate89H8Core.B104 y x
    decide +kernel
  rw [acceleratedScoreHybrid_eq Erdos23Certificate89H8Core.B104 symmetric Erdos23Certificate89H8Core.tags104_2  Erdos23Certificate89H8Core.tags104_3  Erdos23Certificate89H8Core.tags104_4  Erdos23Certificate89H8Core.tags104_6
    Erdos23Certificate89H8Core.tagsOK104_2 Erdos23Certificate89H8Core.labelsOK104_2 Erdos23Certificate89H8Core.tagsOK104_3 Erdos23Certificate89H8Core.labelsOK104_3 Erdos23Certificate89H8Core.tagsOK104_4 Erdos23Certificate89H8Core.labelsOK104_4 Erdos23Certificate89H8Core.tagsOK104_6 Erdos23Certificate89H8Core.labelsOK104_6]
  unfold acceleratedScoreHybrid
  rw [Erdos23Certificate89H8Core.score104_0, Erdos23Certificate89H8Core.score104_1, Erdos23Certificate89H8Core.score104_2, Erdos23Certificate89H8Core.score104_3, Erdos23Certificate89H8Core.score104_4, Erdos23Certificate89H8Core.score104_5, Erdos23Certificate89H8Core.score104_6, Erdos23Certificate89H8Core.score104_7, Erdos23Certificate89H8Core.score104_8, Erdos23Certificate89H8Core.score104_9, Erdos23Certificate89H8Core.score104_10, Erdos23Certificate89H8Core.score104_11, Erdos23Certificate89H8Core.score104_12, Erdos23Certificate89H8Core.score104_13, Erdos23Certificate89H8Core.score104_14, Erdos23Certificate89H8Core.score104_15, Erdos23Certificate89H8Core.score104_16, Erdos23Certificate89H8Core.score104_17, Erdos23Certificate89H8Core.score104_18, Erdos23Certificate89H8Core.score104_19, Erdos23Certificate89H8Core.score104_20, Erdos23Certificate89H8Core.score104_21, Erdos23Certificate89H8Core.score104_22, Erdos23Certificate89H8Core.score104_23, Erdos23Certificate89H8Core.score104_24, Erdos23Certificate89H8Core.score104_25, Erdos23Certificate89H8Core.score104_26, Erdos23Certificate89H8Core.score104_27]
  decide +kernel

end Erdos23Certificate89H8
