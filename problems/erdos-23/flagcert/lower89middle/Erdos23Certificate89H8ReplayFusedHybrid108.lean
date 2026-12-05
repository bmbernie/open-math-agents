import Erdos23Certificate89H8AcceleratedScoreFusedHybrid

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B108 : Matrix 8 := fromRows 8 #[6, 9, 209, 226, 36, 24, 12, 12]

def tags108_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (0, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (0, [2, 3]), (1, [2, 4]), (0, [2, 5]), (1, [2, 6]), (1, [2, 7]), (0, [3, 4]), (1, [3, 5]), (1, [3, 6]), (1, [3, 7]), (1, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK108_2 : checkFootprintTags B108 2 tags108_2 = true := by decide +kernel
theorem labelsOK108_2 : checkTagLabels models2 tags108_2 = true := by decide +kernel

def tags108_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (1, [0, 1, 4]), (1, [0, 1, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (1, [0, 2, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (3, [2, 0, 6]), (3, [2, 0, 7]), (0, [0, 3, 4]), (1, [3, 5, 0]), (1, [3, 6, 0]), (1, [3, 7, 0]), (1, [4, 5, 0]), (0, [0, 4, 6]), (0, [0, 4, 7]), (0, [0, 5, 6]), (0, [0, 5, 7]), (0, [0, 6, 7]), (1, [1, 3, 2]), (1, [2, 4, 1]), (0, [1, 2, 5]), (1, [2, 6, 1]), (1, [2, 7, 1]), (1, [1, 3, 4]), (3, [3, 1, 5]), (3, [3, 1, 6]), (3, [3, 1, 7]), (1, [4, 5, 1]), (0, [1, 4, 6]), (0, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (1, [2, 4, 3]), (1, [3, 5, 2]), (3, [6, 2, 3]), (3, [7, 2, 3]), (3, [4, 2, 5]), (3, [2, 4, 6]), (3, [2, 4, 7]), (1, [2, 6, 5]), (1, [2, 7, 5]), (3, [2, 6, 7]), (3, [5, 3, 4]), (1, [3, 6, 4]), (1, [3, 7, 4]), (3, [3, 5, 6]), (3, [3, 5, 7]), (3, [3, 6, 7]), (1, [4, 5, 6]), (1, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK108_3 : checkFootprintTags B108 3 tags108_3 = true := by decide +kernel
theorem labelsOK108_3 : checkTagLabels models3 tags108_3 = true := by decide +kernel

def tags108_4 : List (RootTag 8) := [(13, [0, 1, 3, 2]), (13, [0, 2, 4, 1]), (3, [0, 1, 2, 5]), (13, [0, 2, 6, 1]), (13, [0, 2, 7, 1]), (3, [1, 0, 3, 4]), (13, [1, 3, 5, 0]), (13, [1, 3, 6, 0]), (13, [1, 3, 7, 0]), (12, [0, 4, 5, 1]), (1, [0, 1, 4, 6]), (1, [0, 1, 4, 7]), (1, [0, 1, 5, 6]), (1, [0, 1, 5, 7]), (1, [0, 1, 6, 7]), (3, [2, 0, 4, 3]), (12, [0, 3, 5, 2]), (13, [2, 6, 3, 0]), (13, [2, 7, 3, 0]), (13, [2, 4, 5, 0]), (11, [2, 0, 4, 6]), (11, [2, 0, 4, 7]), (3, [2, 0, 6, 5]), (3, [2, 0, 7, 5]), (11, [2, 0, 6, 7]), (3, [5, 3, 4, 0]), (1, [3, 6, 0, 4]), (1, [3, 7, 0, 4]), (3, [3, 5, 6, 0]), (3, [3, 5, 7, 0]), (3, [3, 6, 7, 0]), (1, [4, 5, 0, 6]), (1, [4, 5, 0, 7]), (0, [0, 4, 6, 7]), (0, [0, 5, 6, 7]), (12, [1, 2, 4, 3]), (3, [3, 1, 5, 2]), (13, [3, 6, 2, 1]), (13, [3, 7, 2, 1]), (3, [4, 2, 5, 1]), (3, [2, 4, 6, 1]), (3, [2, 4, 7, 1]), (1, [2, 6, 1, 5]), (1, [2, 7, 1, 5]), (3, [2, 6, 7, 1]), (13, [3, 5, 4, 1]), (3, [3, 1, 6, 4]), (3, [3, 1, 7, 4]), (11, [3, 1, 5, 6]), (11, [3, 1, 5, 7]), (11, [3, 1, 6, 7]), (1, [4, 5, 1, 6]), (1, [4, 5, 1, 7]), (0, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [4, 5, 3, 2]), (13, [2, 6, 3, 4]), (13, [2, 7, 3, 4]), (13, [3, 6, 2, 5]), (13, [3, 7, 2, 5]), (30, [2, 3, 6, 7]), (13, [2, 4, 5, 6]), (13, [2, 4, 5, 7]), (11, [2, 4, 6, 7]), (3, [2, 6, 7, 5]), (13, [3, 5, 4, 6]), (13, [3, 5, 4, 7]), (3, [3, 6, 7, 4]), (11, [3, 5, 6, 7]), (1, [4, 5, 6, 7])]
theorem tagsOK108_4 : checkFootprintTags B108 4 tags108_4 = true := by decide +kernel
theorem labelsOK108_4 : checkTagLabels models4 tags108_4 = true := by decide +kernel

def tags108_6 : List (RootTag 8) := [(3440, [0, 3, 4, 5, 2, 1]), (1260, [2, 1, 3, 6, 0, 4]), (1260, [2, 1, 3, 7, 0, 4]), (1260, [3, 0, 2, 6, 1, 5]), (1260, [3, 0, 2, 7, 1, 5]), (3308, [2, 3, 1, 0, 6, 7]), (1187, [2, 0, 4, 5, 1, 6]), (1187, [2, 0, 4, 5, 1, 7]), (1101, [2, 0, 1, 4, 6, 7]), (77, [2, 0, 1, 6, 7, 5]), (1187, [3, 1, 5, 4, 0, 6]), (1187, [3, 1, 5, 4, 0, 7]), (77, [3, 1, 0, 6, 7, 4]), (1101, [3, 1, 0, 5, 6, 7]), (12, [0, 4, 5, 1, 6, 7]), (1260, [2, 3, 5, 4, 6, 0]), (1260, [2, 3, 5, 4, 7, 0]), (1118, [2, 3, 6, 7, 0, 4]), (1182, [2, 3, 6, 7, 5, 0]), (1101, [2, 4, 5, 0, 6, 7]), (77, [3, 5, 4, 6, 7, 0]), (1260, [3, 2, 4, 5, 6, 1]), (1260, [3, 2, 4, 5, 7, 1]), (1182, [2, 3, 6, 7, 1, 4]), (1118, [3, 2, 6, 7, 1, 5]), (77, [2, 4, 5, 6, 7, 1]), (1101, [3, 5, 4, 1, 6, 7]), (3308, [2, 3, 5, 4, 6, 7])]
theorem tagsOK108_6 : checkFootprintTags B108 6 tags108_6 = true := by decide +kernel
theorem labelsOK108_6 : checkTagLabels models6 tags108_6 = true := by decide +kernel


theorem score108_0 : Erdos23Certificate89H8.block0 B108 = (-21796682915108344320000000000000) := by decide +kernel


theorem score108_1 : fastTagged1 B108 tags108_4 + 0 = (-10095691253897135041946512888320) := by decide +kernel


theorem score108_2 : Erdos23Certificate89H8.independentPairScore B108 + (tg3 B108 tags108_6 + 0) = (0) := by decide +kernel


theorem score108_3 : fastTagged4 B108 tags108_4 + 0 = (3157737641244704473816952044800) := by decide +kernel


theorem score108_4 : taggedBlock4 B108 tags108_6 = (0) := by decide +kernel


theorem score108_5 : Erdos23Certificate89H8.block5 B108 = (-361333250819735040000000000000) := by decide +kernel


theorem score108_6 : taggedBlock6 B108 tags108_6 = (-23369420551549393924452799488000) := by decide +kernel


theorem score108_7 : taggedBlock7 B108 tags108_6 = (-5346464742154494551253165120000) := by decide +kernel


theorem score108_8 : fastTagged15 B108 tags108_4 + 0 = (23119865090487509562204852096000) := by decide +kernel


theorem score108_9 : taggedBlock9 B108 tags108_6 = (0) := by decide +kernel


theorem score108_10 : fastTagged21 B108 tags108_4 + 0 = (18877754280673479502463541903360) := by decide +kernel


theorem score108_11 : taggedBlock11 B108 tags108_6 = (0) := by decide +kernel


theorem score108_12 : taggedBlock12 B108 tags108_6 = (0) := by decide +kernel


theorem score108_13 : memoGram29 B108 tags108_3 + 0 = (-14615190407806794282744279936000) := by decide +kernel


theorem score108_14 : fusedGram30 B108 tags108_4 + 0 = (10368788033562411512727517893120) := by decide +kernel


theorem score108_15 : fastTagged31 B108 tags108_4 + 0 = (1116372901737702180272973296640) := by decide +kernel


theorem score108_16 : taggedBlock16 B108 tags108_6 = (-1261731572388080640000000000000) := by decide +kernel


theorem score108_17 : memoGram37 B108 tags108_3 + 0 = (-9586145153217574888156363507200) := by decide +kernel


theorem score108_18 : taggedBlock18 B108 tags108_6 = (-2562554753782974720000000000000) := by decide +kernel


theorem score108_19 : fastTagged43 B108 tags108_4 + 0 = (23339520867836253514915617776640) := by decide +kernel


theorem score108_20 : taggedBlock20 B108 tags108_6 = (705175060972757760000000000000) := by decide +kernel


theorem score108_21 : memoGram48 B108 tags108_3 + 0 = (1836910716927915848509837747200) := by decide +kernel


theorem score108_22 : quadFast49 B108 tags108_2 + 0 = (-1888589280436264843898053824000) := by decide +kernel


theorem score108_23 : taggedBlock23 B108 tags108_6 = (-2259917612583079680000000000000) := by decide +kernel


theorem score108_24 : memoGram51 B108 tags108_2 + 0 = (-2287969900381498904478709401600) := by decide +kernel


theorem score108_25 : Erdos23Certificate89H8.block25 B108 = (14273352108399073536000000000000) := by decide +kernel


theorem score108_26 : taggedBlock26 B108 tags108_6 = (0) := by decide +kernel


theorem score108_27 : Erdos23Certificate89H8.compressedBlock27 B108 = (-1465309245919559040000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked108 : score (Erdos23Enumeration.matrix 8 0x1866113) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B108 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B108 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B108 x y = Erdos23Certificate89H8Core.B108 y x
    decide +kernel
  rw [acceleratedScoreFusedHybrid_eq Erdos23Certificate89H8Core.B108 symmetric Erdos23Certificate89H8Core.tags108_2  Erdos23Certificate89H8Core.tags108_3  Erdos23Certificate89H8Core.tags108_4  Erdos23Certificate89H8Core.tags108_6
    Erdos23Certificate89H8Core.tagsOK108_2 Erdos23Certificate89H8Core.labelsOK108_2 Erdos23Certificate89H8Core.tagsOK108_3 Erdos23Certificate89H8Core.labelsOK108_3 Erdos23Certificate89H8Core.tagsOK108_4 Erdos23Certificate89H8Core.labelsOK108_4 Erdos23Certificate89H8Core.tagsOK108_6 Erdos23Certificate89H8Core.labelsOK108_6]
  unfold acceleratedScoreFusedHybrid
  rw [Erdos23Certificate89H8Core.score108_0, Erdos23Certificate89H8Core.score108_1, Erdos23Certificate89H8Core.score108_2, Erdos23Certificate89H8Core.score108_3, Erdos23Certificate89H8Core.score108_4, Erdos23Certificate89H8Core.score108_5, Erdos23Certificate89H8Core.score108_6, Erdos23Certificate89H8Core.score108_7, Erdos23Certificate89H8Core.score108_8, Erdos23Certificate89H8Core.score108_9, Erdos23Certificate89H8Core.score108_10, Erdos23Certificate89H8Core.score108_11, Erdos23Certificate89H8Core.score108_12, Erdos23Certificate89H8Core.score108_13, Erdos23Certificate89H8Core.score108_14, Erdos23Certificate89H8Core.score108_15, Erdos23Certificate89H8Core.score108_16, Erdos23Certificate89H8Core.score108_17, Erdos23Certificate89H8Core.score108_18, Erdos23Certificate89H8Core.score108_19, Erdos23Certificate89H8Core.score108_20, Erdos23Certificate89H8Core.score108_21, Erdos23Certificate89H8Core.score108_22, Erdos23Certificate89H8Core.score108_23, Erdos23Certificate89H8Core.score108_24, Erdos23Certificate89H8Core.score108_25, Erdos23Certificate89H8Core.score108_26, Erdos23Certificate89H8Core.score108_27]
  decide +kernel

end Erdos23Certificate89H8
