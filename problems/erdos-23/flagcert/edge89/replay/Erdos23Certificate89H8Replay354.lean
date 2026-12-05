import Erdos23Certificate89H8AcceleratedScore

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


def B354 : Matrix 8 := fromRows 8 #[102, 25, 25, 38, 6, 9, 1, 0]

def tags354_2 : List (RootTag 8) := [(1, [0, 1]), (1, [0, 2]), (0, [0, 3]), (0, [0, 4]), (1, [0, 5]), (1, [0, 6]), (0, [0, 7]), (0, [1, 2]), (1, [1, 3]), (1, [1, 4]), (0, [1, 5]), (0, [1, 6]), (0, [1, 7]), (1, [2, 3]), (1, [2, 4]), (0, [2, 5]), (0, [2, 6]), (0, [2, 7]), (0, [3, 4]), (1, [3, 5]), (0, [3, 6]), (0, [3, 7]), (0, [4, 5]), (0, [4, 6]), (0, [4, 7]), (0, [5, 6]), (0, [5, 7]), (0, [6, 7])]
theorem tagsOK354_2 : checkFootprintTags B354 2 tags354_2 = true := by decide +kernel
theorem labelsOK354_2 : checkTagLabels models2 tags354_2 = true := by decide +kernel

def tags354_3 : List (RootTag 8) := [(3, [0, 1, 2]), (3, [1, 0, 3]), (3, [1, 0, 4]), (3, [0, 1, 5]), (3, [0, 1, 6]), (1, [0, 1, 7]), (3, [2, 0, 3]), (3, [2, 0, 4]), (3, [0, 2, 5]), (3, [0, 2, 6]), (1, [0, 2, 7]), (0, [0, 3, 4]), (3, [5, 0, 3]), (1, [0, 6, 3]), (0, [0, 3, 7]), (1, [0, 5, 4]), (1, [0, 6, 4]), (0, [0, 4, 7]), (3, [0, 5, 6]), (1, [0, 5, 7]), (1, [0, 6, 7]), (3, [3, 1, 2]), (3, [4, 1, 2]), (0, [1, 2, 5]), (0, [1, 2, 6]), (0, [1, 2, 7]), (3, [1, 3, 4]), (3, [3, 1, 5]), (1, [1, 3, 6]), (1, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]), (1, [1, 4, 7]), (0, [1, 5, 6]), (0, [1, 5, 7]), (0, [1, 6, 7]), (3, [2, 3, 4]), (3, [3, 2, 5]), (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]), (1, [2, 4, 6]), (1, [2, 4, 7]), (0, [2, 5, 6]), (0, [2, 5, 7]), (0, [2, 6, 7]), (1, [3, 5, 4]), (0, [3, 4, 6]), (0, [3, 4, 7]), (1, [3, 5, 6]), (1, [3, 5, 7]), (0, [3, 6, 7]), (0, [4, 5, 6]), (0, [4, 5, 7]), (0, [4, 6, 7]), (0, [5, 6, 7])]
theorem tagsOK354_3 : checkFootprintTags B354 3 tags354_3 = true := by decide +kernel
theorem labelsOK354_3 : checkTagLabels models3 tags354_3 = true := by decide +kernel

def tags354_4 : List (RootTag 8) := [(30, [0, 3, 1, 2]), (30, [0, 4, 1, 2]), (11, [0, 1, 2, 5]), (11, [0, 1, 2, 6]), (3, [0, 1, 2, 7]), (11, [1, 0, 3, 4]), (30, [0, 3, 1, 5]), (13, [0, 1, 3, 6]), (3, [1, 0, 3, 7]), (13, [0, 1, 4, 5]), (13, [0, 1, 4, 6]), (3, [1, 0, 4, 7]), (11, [0, 1, 5, 6]), (3, [0, 1, 5, 7]), (3, [0, 1, 6, 7]), (11, [2, 0, 3, 4]), (30, [0, 3, 2, 5]), (13, [0, 2, 3, 6]), (3, [2, 0, 3, 7]), (13, [0, 2, 4, 5]), (13, [0, 2, 4, 6]), (3, [2, 0, 4, 7]), (11, [0, 2, 5, 6]), (3, [0, 2, 5, 7]), (3, [0, 2, 6, 7]), (3, [5, 0, 3, 4]), (1, [0, 6, 3, 4]), (0, [0, 3, 4, 7]), (13, [0, 5, 3, 6]), (3, [5, 0, 3, 7]), (1, [0, 6, 3, 7]), (3, [0, 5, 6, 4]), (1, [0, 5, 4, 7]), (1, [0, 6, 4, 7]), (3, [0, 5, 6, 7]), (30, [1, 2, 3, 4]), (11, [3, 1, 2, 5]), (3, [3, 1, 2, 6]), (3, [3, 1, 2, 7]), (3, [4, 1, 2, 5]), (3, [4, 1, 2, 6]), (3, [4, 1, 2, 7]), (0, [1, 2, 5, 6]), (0, [1, 2, 5, 7]), (0, [1, 2, 6, 7]), (13, [1, 3, 5, 4]), (3, [1, 3, 4, 6]), (3, [1, 3, 4, 7]), (3, [3, 1, 5, 6]), (3, [3, 1, 5, 7]), (1, [1, 3, 6, 7]), (1, [1, 4, 5, 6]), (1, [1, 4, 5, 7]), (1, [1, 4, 6, 7]), (0, [1, 5, 6, 7]), (13, [2, 3, 5, 4]), (3, [2, 3, 4, 6]), (3, [2, 3, 4, 7]), (3, [3, 2, 5, 6]), (3, [3, 2, 5, 7]), (1, [2, 3, 6, 7]), (1, [2, 4, 5, 6]), (1, [2, 4, 5, 7]), (1, [2, 4, 6, 7]), (0, [2, 5, 6, 7]), (1, [3, 5, 4, 6]), (1, [3, 5, 4, 7]), (0, [3, 4, 6, 7]), (1, [3, 5, 6, 7]), (0, [4, 5, 6, 7])]
theorem tagsOK354_4 : checkFootprintTags B354 4 tags354_4 = true := by decide +kernel
theorem labelsOK354_4 : checkTagLabels models4 tags354_4 = true := by decide +kernel

def tags354_6 : List (RootTag 8) := [(3576, [0, 3, 4, 1, 2, 5]), (3302, [1, 2, 0, 6, 3, 4]), (222, [1, 2, 0, 3, 4, 7]), (1246, [0, 3, 1, 2, 5, 6]), (222, [0, 3, 1, 2, 5, 7]), (94, [0, 3, 1, 2, 6, 7]), (1118, [0, 4, 1, 2, 5, 6]), (94, [0, 4, 1, 2, 5, 7]), (94, [0, 4, 1, 2, 6, 7]), (75, [0, 1, 2, 5, 6, 7]), (1197, [0, 1, 3, 5, 4, 6]), (94, [1, 5, 0, 3, 4, 7]), (77, [1, 0, 6, 3, 4, 7]), (94, [0, 3, 1, 5, 6, 7]), (77, [0, 1, 4, 5, 6, 7]), (1197, [0, 2, 3, 5, 4, 6]), (94, [2, 5, 0, 3, 4, 7]), (77, [2, 0, 6, 3, 4, 7]), (94, [0, 3, 2, 5, 6, 7]), (77, [0, 2, 4, 5, 6, 7]), (13, [0, 5, 3, 6, 4, 7]), (94, [3, 4, 1, 2, 5, 6]), (94, [3, 4, 1, 2, 5, 7]), (30, [1, 2, 3, 4, 6, 7]), (11, [3, 1, 2, 5, 6, 7]), (3, [4, 1, 2, 5, 6, 7]), (13, [1, 3, 5, 4, 6, 7]), (13, [2, 3, 5, 4, 6, 7])]
theorem tagsOK354_6 : checkFootprintTags B354 6 tags354_6 = true := by decide +kernel
theorem labelsOK354_6 : checkTagLabels models6 tags354_6 = true := by decide +kernel


theorem score354_0 : Erdos23Certificate89H8.block0 B354 = (-8924626075477432320000000000000) := by decide +kernel


theorem score354_1 : fastTagged1 B354 tags354_4 + 0 = (0) := by decide +kernel


theorem score354_2 : Erdos23Certificate89H8.independentPairScore B354 + (tg3 B354 tags354_6 + 0) = (0) := by decide +kernel


theorem score354_3 : fastTagged4 B354 tags354_4 + 0 = (1272993121431900010755539942400) := by decide +kernel


theorem score354_4 : taggedBlock4 B354 tags354_6 = (-7126616414628968513279639616000) := by decide +kernel


theorem score354_5 : Erdos23Certificate89H8.block5 B354 = (-1820459839859337600000000000000) := by decide +kernel


theorem score354_6 : taggedBlock6 B354 tags354_6 = (-14530145234311179408222058464000) := by decide +kernel


theorem score354_7 : taggedBlock7 B354 tags354_6 = (0) := by decide +kernel


theorem score354_8 : fastTagged15 B354 tags354_4 + 0 = (-4459777992797759600914411804800) := by decide +kernel


theorem score354_9 : taggedBlock9 B354 tags354_6 = (-5421847689749050560000000000000) := by decide +kernel


theorem score354_10 : fastTagged21 B354 tags354_4 + 0 = (5376565375890901777167851600640) := by decide +kernel


theorem score354_11 : taggedBlock11 B354 tags354_6 = (-337571109108636480000000000000) := by decide +kernel


theorem score354_12 : taggedBlock12 B354 tags354_6 = (-7357351904463274560000000000000) := by decide +kernel


theorem score354_13 : fastTagged29 B354 tags354_3 + 0 = (-1128510407377448644209277478400) := by decide +kernel


theorem score354_14 : fastTagged30 B354 tags354_4 + 0 = (-4500631046747378390861641098240) := by decide +kernel


theorem score354_15 : fastTagged31 B354 tags354_4 + 0 = (10196848175957112321752866993920) := by decide +kernel


theorem score354_16 : taggedBlock16 B354 tags354_6 = (1385954551384769520000000000000) := by decide +kernel


theorem score354_17 : fastTagged37 B354 tags354_3 + 0 = (-18480308728720229014104205401600) := by decide +kernel


theorem score354_18 : taggedBlock18 B354 tags354_6 = (711308804428031040000000000000) := by decide +kernel


theorem score354_19 : fastTagged43 B354 tags354_4 + 0 = (20276033039396449470157767367680) := by decide +kernel


theorem score354_20 : taggedBlock20 B354 tags354_6 = (34260801792881368320000000000000) := by decide +kernel


theorem score354_21 : fastTagged48 B354 tags354_3 + 0 = (502628539699633504815252672000) := by decide +kernel


theorem score354_22 : fastTagged49 B354 tags354_2 + 0 = (-964965226283542067023440000000) := by decide +kernel


theorem score354_23 : taggedBlock23 B354 tags354_6 = (-1129958806291539840000000000000) := by decide +kernel


theorem score354_24 : fastTagged51 B354 tags354_2 + 0 = (669887552730220987405568371200) := by decide +kernel


theorem score354_25 : Erdos23Certificate89H8.block25 B354 = (2072481369197057280000000000000) := by decide +kernel


theorem score354_26 : taggedBlock26 B354 tags354_6 = (0) := by decide +kernel


theorem score354_27 : Erdos23Certificate89H8.compressedBlock27 B354 = (-665643231143795520000000000000) := by decide +kernel

end Erdos23Certificate89H8Core

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000


theorem checked354 : score (Erdos23Enumeration.matrix 8 0xa5b3) < 0 := by
  rw [← packedMatrix_eq]
  change score Erdos23Certificate89H8Core.B354 < 0
  have symmetric : Symmetric Erdos23Certificate89H8Core.B354 := by
    change ∀ x y : Fin 8, Erdos23Certificate89H8Core.B354 x y = Erdos23Certificate89H8Core.B354 y x
    decide +kernel
  rw [acceleratedScore_eq Erdos23Certificate89H8Core.B354 symmetric Erdos23Certificate89H8Core.tags354_2  Erdos23Certificate89H8Core.tags354_3  Erdos23Certificate89H8Core.tags354_4  Erdos23Certificate89H8Core.tags354_6
    Erdos23Certificate89H8Core.tagsOK354_2 Erdos23Certificate89H8Core.labelsOK354_2 Erdos23Certificate89H8Core.tagsOK354_3 Erdos23Certificate89H8Core.labelsOK354_3 Erdos23Certificate89H8Core.tagsOK354_4 Erdos23Certificate89H8Core.labelsOK354_4 Erdos23Certificate89H8Core.tagsOK354_6 Erdos23Certificate89H8Core.labelsOK354_6]
  unfold acceleratedScore
  rw [Erdos23Certificate89H8Core.score354_0, Erdos23Certificate89H8Core.score354_1, Erdos23Certificate89H8Core.score354_2, Erdos23Certificate89H8Core.score354_3, Erdos23Certificate89H8Core.score354_4, Erdos23Certificate89H8Core.score354_5, Erdos23Certificate89H8Core.score354_6, Erdos23Certificate89H8Core.score354_7, Erdos23Certificate89H8Core.score354_8, Erdos23Certificate89H8Core.score354_9, Erdos23Certificate89H8Core.score354_10, Erdos23Certificate89H8Core.score354_11, Erdos23Certificate89H8Core.score354_12, Erdos23Certificate89H8Core.score354_13, Erdos23Certificate89H8Core.score354_14, Erdos23Certificate89H8Core.score354_15, Erdos23Certificate89H8Core.score354_16, Erdos23Certificate89H8Core.score354_17, Erdos23Certificate89H8Core.score354_18, Erdos23Certificate89H8Core.score354_19, Erdos23Certificate89H8Core.score354_20, Erdos23Certificate89H8Core.score354_21, Erdos23Certificate89H8Core.score354_22, Erdos23Certificate89H8Core.score354_23, Erdos23Certificate89H8Core.score354_24, Erdos23Certificate89H8Core.score354_25, Erdos23Certificate89H8Core.score354_26, Erdos23Certificate89H8Core.score354_27]
  decide +kernel

end Erdos23Certificate89H8
