import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B322 : Matrix 8 := fromRows 8 #[6, 57, 25, 6, 6, 66, 32, 0]

def tags322_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (0, [0, 5]), (0, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (1, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (0, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (1, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK322_2 : checkFootprintTags B322 2 tags322_2 = true := by decide +kernel
theorem labelsOK322_2 : checkTagLabels models2 tags322_2 = true := by decide +kernel

def tags322_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [1, 0, 5]), (1, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (1, [0, 2, 5]), (1, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (0, [0, 3, 5]), (0, [0, 3, 6]), (0, [0, 3, 7]), (0, [0, 4, 5]), (0, [0, 4, 6]), (0, [0, 4, 7]), (1, [5, 6, 0]), (0, [0, 5, 7]), (0, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (1, [1, 5, 2]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [1, 3, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (3, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (3, [5, 1, 6]), (1, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (1, [2, 3, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (1, [5, 6, 2]), (0, [2, 5, 7]), (0, [2, 6, 7]), (0, [3, 4, 5]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [5, 6, 3]), (0, [3, 5, 7]), (0, [3, 6, 7]), (1, [5, 6, 4]), (0, [4, 5, 7]), (0, [4, 6, 7]), (1, [5, 6, 7])]
theorem tagsOK322_3 : checkFootprintTags B322 3 tags322_3 = true := by decide +kernel
theorem labelsOK322_3 : checkTagLabels models3 tags322_3 = true := by decide +kernel

def tags322_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (13, [0, 1, 5, 2]), (3, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (11, [1, 0, 3, 5]), (3, [1, 0, 3, 6]), (3, [1, 0, 3, 7]), (11, [1, 0, 4, 5]), (3, [1, 0, 4, 6]), (3, [1, 0, 4, 7]), (13, [1, 5, 6, 0]), (3, [1, 0, 5, 7]), (1, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (3, [2, 0, 3, 5]), (3, [2, 0, 3, 6]), (3, [2, 0, 3, 7]), (3, [2, 0, 4, 5]), (3, [2, 0, 4, 6]), (3, [2, 0, 4, 7]), (12, [0, 5, 6, 2]), (1, [0, 2, 5, 7]), (1, [0, 2, 6, 7]), (0, [0, 3, 4, 5]), (0, [0, 3, 4, 6]), (0, [0, 3, 4, 7]), (1, [5, 6, 0, 3]), (0, [0, 3, 5, 7]), (0, [0, 3, 6, 7]), (1, [5, 6, 0, 4]), (0, [0, 4, 5, 7]), (0, [0, 4, 6, 7]), (1, [5, 6, 0, 7]), (30, [1, 2, 3, 4]), (13, [1, 3, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (13, [1, 4, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (3, [5, 1, 6, 2]), (1, [1, 5, 2, 7]), (0, [1, 2, 6, 7]), (11, [1, 3, 4, 5]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (13, [1, 5, 6, 3]), (3, [1, 3, 5, 7]), (1, [1, 3, 6, 7]), (13, [1, 5, 6, 4]), (3, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (3, [5, 1, 6, 7]), (3, [2, 3, 4, 5]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (12, [2, 5, 6, 3]), (1, [2, 3, 5, 7]), (1, [2, 3, 6, 7]), (12, [2, 5, 6, 4]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (1, [5, 6, 2, 7]), (1, [5, 6, 3, 4]), (0, [3, 4, 5, 7]), (0, [3, 4, 6, 7]), (1, [5, 6, 3, 7]), (1, [5, 6, 4, 7])]
theorem tagsOK322_4 : checkFootprintTags B322 4 tags322_4 = true := by decide +kernel
theorem labelsOK322_4 : checkTagLabels models4 tags322_4 = true := by decide +kernel

def tags322_6 : List (RootTag 8) := [(1246, [1, 2, 0, 3, 4, 5]), (222, [1, 2, 0, 3, 4, 6]), (222, [1, 2, 0, 3, 4, 7]), (3298, [1, 2, 5, 6, 0, 3]), (94, [1, 2, 0, 3, 5, 7]), (30, [0, 3, 1, 2, 6, 7]), (3298, [1, 2, 5, 6, 0, 4]), (94, [1, 2, 0, 4, 5, 7]), (30, [0, 4, 1, 2, 6, 7]), (86, [0, 5, 1, 6, 2, 7]), (1101, [1, 5, 6, 0, 3, 4]), (75, [1, 0, 3, 4, 5, 7]), (11, [1, 0, 3, 4, 6, 7]), (77, [1, 5, 6, 0, 3, 7]), (77, [1, 5, 6, 0, 4, 7]), (1100, [2, 5, 6, 0, 3, 4]), (11, [2, 0, 3, 4, 5, 7]), (11, [2, 0, 3, 4, 6, 7]), (76, [2, 5, 6, 0, 3, 7]), (76, [2, 5, 6, 0, 4, 7]), (1, [5, 6, 0, 3, 4, 7]), (3298, [1, 2, 5, 6, 3, 4]), (94, [1, 2, 3, 4, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (86, [3, 5, 1, 6, 2, 7]), (86, [4, 5, 1, 6, 2, 7]), (77, [1, 5, 6, 3, 4, 7]), (76, [2, 5, 6, 3, 4, 7])]
theorem tagsOK322_6 : checkFootprintTags B322 6 tags322_6 = true := by decide +kernel
theorem labelsOK322_6 : checkTagLabels models6 tags322_6 = true := by decide +kernel


theorem score322_0 : Erdos23Certificate89H8.block0 B322 = (3947430764153479680000000000000) := by decide +kernel


theorem score322_1 : fastTagged1 B322 tags322_4 + 0 = (7604414152980684954791689834560) := by decide +kernel


theorem score322_2 : Erdos23Certificate89H8.independentPairScore B322 + (tg3 B322 tags322_6 + 0) = (0) := by decide +kernel


theorem score322_3 : fastTagged4 B322 tags322_4 + 0 = (3765548991258958162982599800000) := by decide +kernel


theorem score322_4 : taggedBlock4 B322 tags322_6 = (0) := by decide +kernel


theorem score322_5 : Erdos23Certificate89H8.block5 B322 = (67930964200028160000000000000) := by decide +kernel


theorem score322_6 : taggedBlock6 B322 tags322_6 = (10453262005664373161633365152000) := by decide +kernel


theorem score322_7 : taggedBlock7 B322 tags322_6 = (0) := by decide +kernel


theorem score322_8 : fastTagged15 B322 tags322_4 + 0 = (-2171580767317185273190026103680) := by decide +kernel


theorem score322_9 : taggedBlock9 B322 tags322_6 = (-884315587532509440000000000000) := by decide +kernel


theorem score322_10 : fastTagged21 B322 tags322_4 + 0 = (1496020001862533151131216812800) := by decide +kernel


theorem score322_11 : taggedBlock11 B322 tags322_6 = (-40172381717093196179339054016000) := by decide +kernel


theorem score322_12 : taggedBlock12 B322 tags322_6 = (0) := by decide +kernel


theorem score322_13 : fastTagged29 B322 tags322_3 + 0 = (-1191337216678171653917906217600) := by decide +kernel


theorem score322_14 : fastTagged30 B322 tags322_4 + 0 = (7872112672170879698490618650880) := by decide +kernel


theorem score322_15 : fastTagged31 B322 tags322_4 + 0 = (-2288528289101436233617645608960) := by decide +kernel


theorem score322_16 : taggedBlock16 B322 tags322_6 = (-16137157630100165905623410880000) := by decide +kernel


theorem score322_17 : fastTagged37 B322 tags322_3 + 0 = (-11732282393176296372189829737600) := by decide +kernel


theorem score322_18 : taggedBlock18 B322 tags322_6 = (1100243900796495840000000000000) := by decide +kernel


theorem score322_19 : fastTagged43 B322 tags322_4 + 0 = (-3231528593050709135236546179840) := by decide +kernel


theorem score322_20 : taggedBlock20 B322 tags322_6 = (11043673024972896000000000000000) := by decide +kernel


theorem score322_21 : fastTagged48 B322 tags322_3 + 0 = (5234447657745795988252998921600) := by decide +kernel


theorem score322_22 : fastTagged49 B322 tags322_2 + 0 = (-1637640203029745655859560288000) := by decide +kernel


theorem score322_23 : taggedBlock23 B322 tags322_6 = (0) := by decide +kernel


theorem score322_24 : fastTagged51 B322 tags322_2 + 0 = (-507533170248007520076853747200) := by decide +kernel


theorem score322_25 : Erdos23Certificate89H8.block25 B322 = (26601135575821107840000000000000) := by decide +kernel


theorem score322_26 : taggedBlock26 B322 tags322_6 = (0) := by decide +kernel


theorem score322_27 : Erdos23Certificate89H8.compressedBlock27 B322 = (638134321101963840000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked322 : score (Erdos23Enumeration.matrix 8 0x1009b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B322 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B322 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B322 x y = Erdos23Certificate89H8Core.B322 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B322 symmetric Erdos23Certificate89H8Core.tags322_2  Erdos23Certificate89H8Core.tags322_3  Erdos23Certificate89H8Core.tags322_4  Erdos23Certificate89H8Core.tags322_6
    Erdos23Certificate89H8Core.tagsOK322_2 Erdos23Certificate89H8Core.labelsOK322_2 Erdos23Certificate89H8Core.tagsOK322_3 Erdos23Certificate89H8Core.labelsOK322_3 Erdos23Certificate89H8Core.tagsOK322_4 Erdos23Certificate89H8Core.labelsOK322_4 Erdos23Certificate89H8Core.tagsOK322_6 Erdos23Certificate89H8Core.labelsOK322_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score322_0, Erdos23Certificate89H8Core.score322_1, Erdos23Certificate89H8Core.score322_2, Erdos23Certificate89H8Core.score322_3, Erdos23Certificate89H8Core.score322_4, Erdos23Certificate89H8Core.score322_5, Erdos23Certificate89H8Core.score322_6, Erdos23Certificate89H8Core.score322_7, Erdos23Certificate89H8Core.score322_8, Erdos23Certificate89H8Core.score322_9, Erdos23Certificate89H8Core.score322_10, Erdos23Certificate89H8Core.score322_11, Erdos23Certificate89H8Core.score322_12, Erdos23Certificate89H8Core.score322_13, Erdos23Certificate89H8Core.score322_14, Erdos23Certificate89H8Core.score322_15, Erdos23Certificate89H8Core.score322_16, Erdos23Certificate89H8Core.score322_17, Erdos23Certificate89H8Core.score322_18, Erdos23Certificate89H8Core.score322_19, Erdos23Certificate89H8Core.score322_20, Erdos23Certificate89H8Core.score322_21, Erdos23Certificate89H8Core.score322_22, Erdos23Certificate89H8Core.score322_23, Erdos23Certificate89H8Core.score322_24, Erdos23Certificate89H8Core.score322_25, Erdos23Certificate89H8Core.score322_26, Erdos23Certificate89H8Core.score322_27]
  decide +kernel

end Erdos23Certificate89H8
